"""EXP-ARM01 (W0-ARM): ARM64 page-alignment smoke test, stdlib-only.

linux/aarch64 ships 4 KiB (generic), 16 KiB (Apple Silicon) and 64 KiB (RHEL)
kernel pages; lcm(4096, 16384, 65536) == 65536, so an artifact offset that is
64 KiB-aligned is page-aligned on every supported host and one `.olean` layout
must be valid on all three. Pins dag.rs `olean_root_ptr_offset` (v4 -> 96,
legacy (2, 1) -> 88), the release_binary.sh `gate()` interpreter allowlist, and
a portable PT_INTERP reader so the gate never depends on binutils.
"""
import math
import re
import struct
import unittest

PAGE_SIZES = (4096, 16384, 65536)
PMD_EXTENT_BYTES = 2 * 1024 * 1024  # ARM64 PMD huge-page extent, valid on every page size
OLEAN_MAGIC = b"olean"
OLEAN_HEADER_PREFIX_BYTES = 80  # magic | rep flags | version field | githash field
OLEAN_GITHASH_FIELD_BYTES = 40  # hdr[40:80], ASCII hex
OLEAN_V4_REP_FLAGS = (4, 1)
OLEAN_V4_ROOT_PTR_OFFSET = 96  # dag.rs: (4, 1, 4.37) -> 96 (legacy (2, 1, <= 4.36) -> 88)
FRAMING_MIN_BYTES = OLEAN_V4_ROOT_PTR_OFFSET + 16
LINUX_INTERPRETERS = ("/lib64/ld-linux-x86-64.so.2", "/lib/ld-linux-aarch64.so.1")
PT_INTERP = 3


def lcm_all(sizes):
    out = 1
    for n in sizes:
        out = out // math.gcd(out, n) * n
    return out


def round_up(offset, alignment):
    return (offset + alignment - 1) // alignment * alignment


UNIVERSAL_PAGE = lcm_all(PAGE_SIZES)  # == 65536


class FramingError(ValueError):
    pass


def v4_header_prefix(version="4.37.1", githash="0123456789abcdef" * 2 + "01234567"):
    assert len(githash) == OLEAN_GITHASH_FIELD_BYTES and len(version) <= 33
    return OLEAN_MAGIC + bytes(OLEAN_V4_REP_FLAGS) + version.encode().ljust(33, b"\0") + githash.encode()


def parse_olean_version_githash(prefix):
    """Mirror dag.rs `parse_olean_header_version_and_githash` on the 80-byte prefix."""
    if not prefix.startswith(OLEAN_MAGIC):
        return None
    field = prefix[7:40]
    end = field.find(0)
    return field[:end if end >= 0 else None].decode(), prefix[40:80].decode("latin-1")


def serialize_v4_framing(region, region_start=None, trailing=b""):
    start = round_up(FRAMING_MIN_BYTES, UNIVERSAL_PAGE) if region_start is None else region_start
    blob = v4_header_prefix() + b"\0" * (OLEAN_V4_ROOT_PTR_OFFSET - OLEAN_HEADER_PREFIX_BYTES)
    blob += struct.pack("<Q", start) + struct.pack("<Q", len(region))
    return blob + b"\0" * (start - len(blob)) + region + trailing


def parse_v4_framing(blob):
    """Validate framing; return (region_start, region_len). Fail closed on any skew."""
    if len(blob) < FRAMING_MIN_BYTES:
        raise FramingError("truncated header")
    if not blob.startswith(OLEAN_MAGIC):
        raise FramingError("bad magic")
    if (blob[5], blob[6]) != OLEAN_V4_REP_FLAGS:
        raise FramingError("unsupported representation flags")
    if not re.fullmatch(rb"[0-9a-fA-F]{40}", blob[40:80]):
        raise FramingError("githash field is not 40 hex bytes")
    region_start, region_len = struct.unpack_from("<QQ", blob, OLEAN_V4_ROOT_PTR_OFFSET)
    if region_start < FRAMING_MIN_BYTES:
        raise FramingError(f"region start {region_start} lands inside the header")
    if region_start % UNIVERSAL_PAGE:
        raise FramingError(f"region start {region_start} is not {UNIVERSAL_PAGE}-byte aligned")
    if len(blob) != region_start + region_len:
        raise FramingError(f"trailing bytes after compacted region: declared end {region_start + region_len}, file is {len(blob)}")
    return region_start, region_len


def pmd_extent_groups(total, page):
    """Group a PMD-extent-tiled region into 2 MiB extents; every boundary page-aligned."""
    if page not in PAGE_SIZES or total % PMD_EXTENT_BYTES or PMD_EXTENT_BYTES % page:
        raise FramingError(f"region {total} is not 2 MiB PMD-tiled at page size {page}")
    return [(off, PMD_EXTENT_BYTES) for off in range(0, total, PMD_EXTENT_BYTES)]


def elf_pt_interp(blob):
    """Portable PT_INTERP reader (ELF64 LE): no readelf/binutils dependency."""
    if blob[:4] != b"\x7fELF" or blob[4:6] != b"\x02\x01":
        raise FramingError("not an ELF64 little-endian image")
    (e_phoff,) = struct.unpack_from("<Q", blob, 0x20)
    e_phentsize, e_phnum = struct.unpack_from("<HH", blob, 0x36)
    for i in range(e_phnum):
        base = e_phoff + i * e_phentsize
        p_type, _flags, p_offset = struct.unpack_from("<IIQ", blob, base)
        if p_type != PT_INTERP:
            continue
        (p_filesz,) = struct.unpack_from("<Q", blob, base + 0x20)
        return blob[p_offset:p_offset + p_filesz].rstrip(b"\0").decode("latin-1")
    return None


def build_elf64_pt_interp(interp):
    payload = interp.encode() + b"\0"
    ehdr = b"\x7fELF" + bytes((2, 1, 1, 0)) + b"\0" * 8
    ehdr += struct.pack("<HHIQQQIHHHHHH", 3, 183, 1, 0, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    return ehdr + struct.pack("<IIQQQQQQ", PT_INTERP, 0, 120, 120, 120,
                              len(payload), len(payload), 1) + payload


def parse_requested_interpreter(readelf_output):
    """Mirror release_binary.sh `gate()`: sed 's/.*Requesting program interpreter: \\(.*\\)\\]/\\1/p'."""
    m = re.search(r"Requesting program interpreter: (.*)\]", readelf_output)
    return m.group(1) if m else None


def elf_interpreter_gate(readelf_output):
    loader = parse_requested_interpreter(readelf_output)
    if loader not in LINUX_INTERPRETERS:
        raise FramingError(f"unexpected Linux ELF interpreter: {loader or 'missing'}")
    return loader


class TestArm64PageAlignment(unittest.TestCase):
    def test_universal_alignment_is_64k(self):
        self.assertEqual(UNIVERSAL_PAGE, 65536)
        self.assertTrue(all(UNIVERSAL_PAGE % page == 0 for page in PAGE_SIZES))

    def test_v4_framing_offsets_are_universally_aligned(self):
        self.assertEqual((OLEAN_V4_ROOT_PTR_OFFSET, 88), (96, 88))  # v4 -> 96, legacy -> 88 (dag.rs)
        prefix = v4_header_prefix()
        self.assertEqual(len(prefix), OLEAN_HEADER_PREFIX_BYTES)
        self.assertEqual(parse_olean_version_githash(prefix), ("4.37.1", prefix[40:80].decode()))
        start, length = parse_v4_framing(serialize_v4_framing(b"payload"))
        self.assertEqual((start, length), (65536, 7))
        self.assertTrue(all(start % page == 0 for page in PAGE_SIZES))

    def test_2mib_pmd_extent_grouping(self):
        self.assertEqual(PMD_EXTENT_BYTES // UNIVERSAL_PAGE, 32)
        for page in PAGE_SIZES:
            padded = round_up(PMD_EXTENT_BYTES * 2 + UNIVERSAL_PAGE * 5, PMD_EXTENT_BYTES)
            groups = pmd_extent_groups(padded, page)
            self.assertEqual(sum(size for _, size in groups), padded)
            self.assertTrue(all(off % page == 0 and size % page == 0 for off, size in groups))

    def test_unaligned_region_starts_are_rejected(self):
        for bad in (0, 3, 4096, 4097, 16384, 32768, 40960, 65537, 65536 + 16384):
            with self.assertRaisesRegex(FramingError, "aligned|inside the header"):
                parse_v4_framing(serialize_v4_framing(b"x", region_start=bad))

    def test_trailing_junk_and_truncation_are_rejected(self):
        blob = serialize_v4_framing(b"payload")
        parse_v4_framing(blob)
        for mangled in (blob + b"\0", blob + b"junk", blob + b"\xde\xad\xbe\xef" * 7, blob[:-1]):
            with self.assertRaisesRegex(FramingError, "trailing bytes"):
                parse_v4_framing(mangled)
        corrupt = bytearray(blob)
        corrupt[5] = 2
        with self.assertRaisesRegex(FramingError, "representation flags"):
            parse_v4_framing(bytes(corrupt))

    def test_elf_interpreter_gate_parity(self):
        x64 = "  INTERP off 0x... [Requesting program interpreter: /lib64/ld-linux-x86-64.so.2]"
        arm = "  INTERP off 0x... [Requesting program interpreter: /lib/ld-linux-aarch64.so.1]"
        for line, want in ((x64, LINUX_INTERPRETERS[0]), (arm, LINUX_INTERPRETERS[1])):
            self.assertEqual(parse_requested_interpreter(line), want)
            self.assertEqual(elf_interpreter_gate(line), want)
        with self.assertRaisesRegex(FramingError, "missing"):
            elf_interpreter_gate("  LOAD off 0x...")
        with self.assertRaisesRegex(FramingError, "/lib/ld-musl-aarch64.so.1"):
            elf_interpreter_gate("[Requesting program interpreter: /lib/ld-musl-aarch64.so.1]")
        self.assertEqual(elf_pt_interp(build_elf64_pt_interp(arm)), arm)
        with self.assertRaisesRegex(FramingError, "not an ELF64"):
            elf_pt_interp(b"")


if __name__ == "__main__":
    unittest.main()
