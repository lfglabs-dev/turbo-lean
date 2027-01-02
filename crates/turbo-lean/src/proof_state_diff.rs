//! Compact Tactic Proof-State Diff Engine (`+` / `-` / `~`) for MCP Agent Loops (Wave 2A Pillar 3).
//!
//! Parses Lean 4 multi-goal tactic states (`case <tag>`, multi-binder hypotheses, `let` values,
//! multi-line types, and `⊢` targets), normalizes macro-hygiene daggers (`x✝¹` -> `x✝`), and emits
//! sub-millisecond compact `+` / `-` / `~` diffs across `turbo_agent_step`, `turbo_check_decl`,
//! `turbo_try_candidates`, and `pool.check`.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

/// Maximum UTF-8 byte budget for compact `+`/`-`/`~` proof-state diff text in MCP responses.
pub const COMPACT_PROOF_DIFF_BYTES: usize = 1536;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedGoalBlock {
    pub case_tag: Option<String>,
    pub hyps: Vec<(String, String)>,
    pub target: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofStateDiff {
    pub before_goals: usize,
    pub after_goals: usize,
    pub closed_goals: usize,
    pub opened_goals: usize,
    pub added: usize,
    pub removed: usize,
    pub modified: usize,
    pub lines: Vec<String>,
    pub compact: String,
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Normalize trailing superscript digits after Lean's macro-hygiene dagger `✝` (`x✝¹` -> `x✝`).
pub fn normalize_hygiene_ident(ident: &str) -> String {
    let trimmed = ident.trim();
    let Some(dagger_byte) = trimmed.find('✝') else {
        return trimmed.to_string();
    };
    let after = dagger_byte + '✝'.len_utf8();
    let tail = &trimmed[after..];
    let is_sup_digit = |c: char| {
        matches!(
            c,
            '⁰' | '¹' | '²' | '³' | '⁴' | '⁵' | '⁶' | '⁷' | '⁸' | '⁹' | '0'..='9'
        )
    };
    if !tail.is_empty() && tail.chars().all(is_sup_digit) {
        trimmed[..after].to_string()
    } else {
        trimmed.to_string()
    }
}

fn is_valid_binder_token(tok: &str) -> bool {
    if tok.is_empty() || matches!(tok, ":" | ":=" | "⊢" | "case") {
        return false;
    }
    let mut chars = tok.chars();
    let first = chars.next().unwrap();
    (first.is_alphabetic() || first == '_' || first == '«')
        && chars.all(|c| {
            c.is_alphanumeric()
                || matches!(
                    c,
                    '_' | '\'' | '?' | '!' | '✝' | '«' | '»'
                        | '⁰' | '¹' | '²' | '³' | '⁴' | '⁵' | '⁶' | '⁷' | '⁸' | '⁹'
                )
        })
}

fn split_hyp_colon(line: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let bytes = line.as_bytes();
    for (idx, ch) in line.char_indices() {
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            ':' if depth == 0 && bytes.get(idx + 1) != Some(&b'=') => {
                let lhs = line[..idx].trim();
                let rhs = line[idx + 1..].trim();
                if !lhs.is_empty()
                    && lhs.split_whitespace().all(is_valid_binder_token)
                {
                    return Some((lhs, rhs));
                }
            }
            _ => {}
        }
    }
    None
}

/// Parse raw Lean tactic goal output (1 or more goals) into structured [`ParsedGoalBlock`]s.
pub fn parse_lean_goal_blocks(raw_goals: &str) -> Vec<ParsedGoalBlock> {
    if raw_goals.trim().is_empty() {
        return Vec::new();
    }
    let mut goals: Vec<ParsedGoalBlock> = Vec::new();
    let mut cur_case: Option<String> = None;
    let mut cur_hyps: Vec<(Vec<String>, String)> = Vec::new();
    let mut cur_target: Option<String> = None;

    let flush_goal = |goals: &mut Vec<ParsedGoalBlock>,
                      cur_case: &mut Option<String>,
                      cur_hyps: &mut Vec<(Vec<String>, String)>,
                      cur_target: &mut Option<String>| {
        if let Some(tgt) = cur_target.take() {
            let mut expanded_hyps = Vec::new();
            for (names, ty) in std::mem::take(cur_hyps) {
                let norm_ty = normalize_ws(&ty);
                for n in names {
                    expanded_hyps.push((n, norm_ty.clone()));
                }
            }
            goals.push(ParsedGoalBlock {
                case_tag: cur_case.take(),
                hyps: expanded_hyps,
                target: normalize_ws(&tgt),
            });
        }
    };

    for full_raw_line in raw_goals.lines() {
        let raw_line = match full_raw_line.find("[TurboLean.") {
            Some(0) => {
                if cur_target.is_some() {
                    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
                }
                continue;
            }
            Some(idx) => &full_raw_line[..idx],
            None => full_raw_line,
        };
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            if cur_target.is_some() {
                flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
            }
            continue;
        }
        if trimmed.starts_with("unsolved goals")
            || trimmed.starts_with("declaration uses 'sorry'")
            || trimmed.starts_with("error:")
            || trimmed.starts_with("warning:")
        {
            if cur_target.is_some() {
                flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
            }
            continue;
        }
        if let Some(after_case) = trimmed.strip_prefix("case ") {
            if !after_case.contains(':') || after_case.split_whitespace().count() <= 4 {
                if cur_target.is_some() {
                    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
                }
                let tag = after_case.trim().to_string();
                if !tag.is_empty() {
                    cur_case = Some(tag);
                }
                continue;
            }
        }
        if let Some(pos) = trimmed.find('⊢') {
            if pos == 0 {
                if cur_target.is_some() {
                    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
                }
                cur_target = Some(trimmed['⊢'.len_utf8()..].trim().to_string());
                continue;
            }
        }
        if cur_target.is_some() {
            // If this non-indented line starts a new hypothesis (`x : T`), the previous goal finished!
            let is_indented = raw_line.starts_with("  ") || raw_line.starts_with('\t');
            if !is_indented && split_hyp_colon(trimmed).is_some() {
                flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
            } else if let Some(ref mut tgt) = cur_target {
                tgt.push(' ');
                tgt.push_str(trimmed);
                continue;
            }
        }
        if let Some((lhs, rhs)) = split_hyp_colon(trimmed) {
            let names: Vec<String> = lhs.split_whitespace().map(str::to_string).collect();
            cur_hyps.push((names, rhs.to_string()));
        } else if let Some((_, last_ty)) = cur_hyps.last_mut() {
            last_ty.push(' ');
            last_ty.push_str(trimmed);
        }
    }
    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
    goals
}

fn format_case_prefix(tag: Option<&str>, show_case: bool) -> String {
    match (tag, show_case) {
        (Some(t), true) if !t.is_empty() => format!("[case {t}] "),
        _ => String::new(),
    }
}

/// Compute a structured & compact `+`/`-`/`~` diff between `before_goals_raw` and `after_goals_raw`
/// (`None` or empty `after_goals_raw` denotes that all goals were closed!).
pub fn compute_proof_state_diff(
    before_goals_raw: &str,
    after_goals_raw: Option<&str>,
) -> Option<ProofStateDiff> {
    let before = parse_lean_goal_blocks(before_goals_raw);
    if before.is_empty() {
        return None;
    }
    let after = after_goals_raw
        .map(parse_lean_goal_blocks)
        .unwrap_or_default();

    let show_case = before.len() > 1
        || after.len() > 1
        || before.iter().any(|g| g.case_tag.is_some())
        || after.iter().any(|g| g.case_tag.is_some());

    let mut lines: Vec<String> = Vec::new();
    let mut added = 0usize;
    let mut removed = 0usize;
    let mut modified = 0usize;
    let mut closed_goals = 0usize;
    let mut opened_goals = 0usize;

    if after.is_empty() {
        for bg in &before {
            let pref = format_case_prefix(bg.case_tag.as_deref(), show_case);
            lines.push(format!("- {pref}⊢ {}", compact_long_span(&bg.target)));
            removed += 1;
            closed_goals += 1;
        }
        let compact_full = lines.join("\n");
        let compact =
            crate::check::truncate_at_char_boundary(&compact_full, COMPACT_PROOF_DIFF_BYTES)
                .to_string();
        return Some(ProofStateDiff {
            before_goals: before.len(),
            after_goals: 0,
            closed_goals,
            opened_goals: 0,
            added,
            removed,
            modified,
            lines,
            compact,
        });
    }

    // Reserve unchanged goals before tag, target and positional alignment.
    let mut matched_after: Vec<Option<usize>> = vec![None; before.len()];
    let mut used_after: HashSet<usize> = HashSet::new();

    let mut unchanged = HashSet::new();
    for (bi, bg) in before.iter().enumerate() {
        if let Some(ai) = after.iter().enumerate().position(|(ai, ag)| {
            !used_after.contains(&ai) && ag.case_tag == bg.case_tag
                && ag.target == bg.target && ag.hyps == bg.hyps
        }) {
            matched_after[bi] = Some(ai);
            used_after.insert(ai);
            unchanged.insert(bi);
        }
    }
    let parents: Vec<_> = before.iter().enumerate()
        .filter(|(i, _)| before.len() == 1 || !unchanged.contains(i))
        .map(|(_, goal)| goal)
        .collect();

    for (bi, bg) in before.iter().enumerate() {
        if unchanged.contains(&bi) { continue; }
        if let Some(ref btag) = bg.case_tag {
            if let Some(ai) = after
                .iter()
                .enumerate()
                .position(|(ai, ag)| !used_after.contains(&ai) && ag.case_tag.as_ref() == Some(btag))
            {
                matched_after[bi] = Some(ai);
                used_after.insert(ai);
            }
        }
    }
    for (bi, slot) in matched_after.iter_mut().enumerate() {
        if slot.is_none() {
            // Prefer exact target match before positional fallback so closing subgoal 1 of 2 reports `- subgoal 1` cleanly!
            if let Some(ai) = after.iter().enumerate().position(|(ai, ag)| {
                !used_after.contains(&ai) && ag.target == before[bi].target
            }) {
                *slot = Some(ai);
                used_after.insert(ai);
            }
        }
    }
    for slot in &mut matched_after {
        if slot.is_none() {
            if let Some(ai) = (0..after.len()).find(|ai| !used_after.contains(ai)) {
                *slot = Some(ai);
                used_after.insert(ai);
            }
        }
    }

    // Precompute newly opened subgoals (relative to matched ancestor) and shared sibling-case hyps.
    let mut unmatched_after: Vec<&ParsedGoalBlock> = Vec::new();
    for (ai, ag) in after.iter().enumerate() {
        if !used_after.contains(&ai) {
            unmatched_after.push(ag);
        }
    }
    let mut opened_entries: Vec<(&ParsedGoalBlock, Vec<(String, String)>)> =
        Vec::with_capacity(unmatched_after.len());
    for ag in &unmatched_after {
        let parent = select_parent_goal(&parents, ag);
        let mut remaining = HashMap::new();
        if let Some(parent) = parent {
            for (name, ty) in &parent.hyps {
                *remaining.entry((normalize_hygiene_ident(name), ty)).or_insert(0usize) += 1;
            }
        }
        let mut new_hyps = Vec::new();
        for hyp in &ag.hyps {
            if let Some(count) = remaining.get_mut(&(normalize_hygiene_ident(&hyp.0), &hyp.1)) {
                if *count > 0 {
                    *count -= 1;
                    continue;
                }
            }
            new_hyps.push(hyp.clone());
        }
        opened_entries.push((ag, new_hyps));
    }

    let mut tagged_new_hyps: Vec<(&str, Vec<(String, String)>)> = Vec::new();
    for (bi, bg) in before.iter().enumerate() {
        let Some(ai) = matched_after[bi] else { continue };
        let ag = &after[ai];
        if bg.case_tag != ag.case_tag {
            if let Some(tag) = ag.case_tag.as_deref().filter(|t| !t.is_empty()) {
                // Match diff_hypotheses by normalized name and occurrence.
                // A changed type on an aligned binder is a modification.
                let mut remaining = HashMap::<String, usize>::new();
                for (name, _) in &bg.hyps {
                    *remaining.entry(normalize_hygiene_ident(name)).or_default() += 1;
                }
                let mut nh = Vec::new();
                for hyp in &ag.hyps {
                    if let Some(count) = remaining.get_mut(&normalize_hygiene_ident(&hyp.0)) {
                        if *count > 0 {
                            *count -= 1;
                            continue;
                        }
                    }
                    nh.push(hyp.clone());
                }
                tagged_new_hyps.push((tag, nh));
            }
        }
    }
    for (ag, new_hyps) in &opened_entries {
        if let Some(tag) = ag.case_tag.as_deref().filter(|t| !t.is_empty()) {
            tagged_new_hyps.push((tag, new_hyps.clone()));
        }
    }

    let mut grouped_keys: HashSet<(String, String, String)> = HashSet::new();
    // A global skip set is safe only when every branch is uniquely identified
    // and no branch adds the same binder twice. Otherwise emit per goal.
    let mut tags = HashSet::new();
    if before.len() == 1 && tagged_new_hyps.len() >= 2
        && after.iter().all(|ag| ag.case_tag.as_deref().is_some_and(|t| !t.is_empty() && tags.insert(t)))
        && tagged_new_hyps.iter().all(|(_, hyps)| {
            let mut seen = HashSet::new();
            hyps.iter().all(|hyp| seen.insert(hyp))
        })
    {
        let mut key_order: Vec<(String, String, String)> = Vec::new();
        let mut key_tags: HashMap<(String, String, String), Vec<String>> = HashMap::new();
        for (tag, new_hyps) in &tagged_new_hyps {
            let mut seen_in_goal: HashSet<(String, String, String)> = HashSet::new();
            for (hn, hty) in new_hyps {
                let key = (normalize_hygiene_ident(hn), hn.clone(), hty.clone());
                if seen_in_goal.insert(key.clone()) {
                    let entry = key_tags.entry(key.clone()).or_insert_with(|| {
                        key_order.push(key.clone());
                        Vec::new()
                    });
                    entry.push((*tag).to_string());
                }
            }
        }
        let mut grouped_emit: Vec<(String, String, String)> = Vec::new();
        for key in key_order {
            if let Some(tags) = key_tags.get(&key) {
                if tags.len() >= 2 {
                    added += tags.len() - 1;
                    grouped_keys.insert(key.clone());
                    grouped_emit.push((format!("[case {}] ", tags.join(", ")), key.1, key.2));
                }
            }
        }
        push_added_hyps(&grouped_emit, &mut lines, &mut added);
    }

    // 1. Diff closed & aligned goals
    let empty_skip: HashSet<(String, String, String)> = HashSet::new();
    for (bi, bg) in before.iter().enumerate() {
        let Some(ai) = matched_after[bi] else {
            let pref = format_case_prefix(bg.case_tag.as_deref(), show_case);
            lines.push(format!("- {pref}⊢ {}", compact_long_span(&bg.target)));
            removed += 1;
            closed_goals += 1;
            continue;
        };
        let ag = &after[ai];
        let pref = format_case_prefix(
            ag.case_tag.as_deref().or(bg.case_tag.as_deref()),
            show_case,
        );
        if bg.case_tag != ag.case_tag {
            if let (Some(bt), Some(at)) = (&bg.case_tag, &ag.case_tag) {
                lines.push(format!("~ case {bt} ⇒ {at}"));
            }
        }
        let skip = if bg.case_tag != ag.case_tag
            && ag.case_tag.as_deref().is_some_and(|t| !t.is_empty())
        {
            &grouped_keys
        } else {
            &empty_skip
        };
        diff_hypotheses(
            &bg.hyps,
            &ag.hyps,
            &pref,
            skip,
            &mut lines,
            &mut added,
            &mut removed,
            &mut modified,
        );
        if bg.target != ag.target {
            lines.push(format!("~ {pref}⊢ {}", format_modified_rhs(&bg.target, &ag.target)));
            modified += 1;
        }
    }

    // 2. Newly opened subgoals (ancestor-matched hyp suppression + sibling case grouping)
    for (ag, new_hyps) in opened_entries {
        opened_goals += 1;
        let pref = format_case_prefix(ag.case_tag.as_deref(), true);
        let per_goal: Vec<(String, String, String)> = new_hyps
            .into_iter()
            .filter(|(hn, hty)| {
                !grouped_keys.contains(&(normalize_hygiene_ident(hn), hn.clone(), hty.clone()))
            })
            .map(|(hn, hty)| (pref.clone(), hn, hty))
            .collect();
        push_added_hyps(&per_goal, &mut lines, &mut added);
        lines.push(format!("+ {pref}⊢ {}", ag.target));
        added += 1;
    }

    if lines.is_empty() {
        lines.push("= (no proof-state change)".to_string());
    }
    let compact_full = lines.join("\n");
    let compact =
        crate::check::truncate_at_char_boundary(&compact_full, COMPACT_PROOF_DIFF_BYTES).to_string();

    Some(ProofStateDiff {
        before_goals: before.len(),
        after_goals: after.len(),
        closed_goals,
        opened_goals,
        added,
        removed,
        modified,
        lines,
        compact,
    })
}

fn format_modified_rhs(before_s: &str, after_s: &str) -> String {
    if before_s.len() < 48 {
        return format!("{before_s} ⇒ {after_s}");
    }
    let btoks: Vec<&str> = before_s.split_whitespace().collect();
    let atoks: Vec<&str> = after_s.split_whitespace().collect();
    let mut p = 0usize;
    while p < btoks.len() && p < atoks.len() && btoks[p] == atoks[p] {
        p += 1;
    }
    let mut s = 0usize;
    while s < btoks.len() - p
        && s < atoks.len() - p
        && btoks[btoks.len() - 1 - s] == atoks[atoks.len() - 1 - s]
    {
        s += 1;
    }
    let shared_bytes: usize = btoks[..p].iter().map(|t| t.len()).sum::<usize>()
        + btoks[btoks.len() - s..].iter().map(|t| t.len()).sum::<usize>()
        + (p + s).saturating_sub(1);
    if p + s >= 4 && shared_bytes >= 24 {
        let mid = btoks[p..btoks.len() - s].join(" ");
        let compacted = if mid.is_empty() {
            if p > 0 && s > 0 {
                format!("{} … {}", btoks[0], btoks[btoks.len() - 1])
            } else {
                "…".to_string()
            }
        } else {
            format!(
                "{}{mid}{}",
                if p > 0 { "… " } else { "" },
                if s > 0 { " …" } else { "" }
            )
        };
        if compacted.len() + 4 < before_s.len() {
            return format!("{compacted} ⇒ {after_s}");
        }
    }
    format!("{before_s} ⇒ {after_s}")
}

fn select_parent_goal<'a>(
    candidates: &[&'a ParsedGoalBlock],
    ag: &ParsedGoalBlock,
) -> Option<&'a ParsedGoalBlock> {
    if let [only] = candidates {
        return Some(*only);
    }
    // Shared binders alone cannot establish ancestry. Only suppress them
    // under a unique most-specific tag. Ambiguous cases retain all additions.
    let tag = ag.case_tag.as_deref()?;
    let matching = candidates.iter().copied().filter(|goal| {
        goal.case_tag.as_deref().is_some_and(|parent| {
            !parent.is_empty() && (tag == parent || tag.starts_with(&format!("{parent}.")))
        })
    });
    let length = |g: &&ParsedGoalBlock| g.case_tag.as_ref().map_or(0, String::len);
    let best = matching.clone().max_by_key(length)?;
    (matching.filter(|g| length(g) == length(&best)).count() == 1).then_some(best)
}

fn push_added_hyps(
    entries: &[(String, String, String)],
    lines: &mut Vec<String>,
    added: &mut usize,
) {
    let mut i = 0usize;
    while i < entries.len() {
        let (pref, _, ty) = &entries[i];
        let mut names = vec![entries[i].1.as_str()];
        let mut j = i + 1;
        while j < entries.len() && &entries[j].0 == pref && &entries[j].2 == ty {
            names.push(entries[j].1.as_str());
            j += 1;
        }
        lines.push(format!("+ {pref}{} : {ty}", names.join(" ")));
        *added += names.len();
        i = j;
    }
}

fn compact_long_span(s: &str) -> String {
    if s.len() < 48 {
        return s.to_string();
    }
    let toks: Vec<&str> = s.split_whitespace().collect();
    if toks.len() > 8 {
        let candidate = format!("{} … {}", toks[..3].join(" "), toks[toks.len() - 3..].join(" "));
        if candidate.len() < s.len() {
            return candidate;
        }
    }
    s.to_string()
}

fn diff_hypotheses(
    before_hyps: &[(String, String)],
    after_hyps: &[(String, String)],
    pref: &str,
    skip_added: &HashSet<(String, String, String)>,
    lines: &mut Vec<String>,
    added: &mut usize,
    removed: &mut usize,
    modified: &mut usize,
) {
    let mut before_by_key: HashMap<String, Vec<&(String, String)>> = HashMap::new();
    for item in before_hyps {
        before_by_key
            .entry(normalize_hygiene_ident(&item.0))
            .or_default()
            .push(item);
    }
    let mut after_by_key: HashMap<String, Vec<&(String, String)>> = HashMap::new();
    for item in after_hyps {
        after_by_key
            .entry(normalize_hygiene_ident(&item.0))
            .or_default()
            .push(item);
    }

    let mut seen_keys: HashSet<String> = HashSet::new();
    let mut pending_added: Vec<(String, String, String)> = Vec::new();
    for (bname, _bty) in before_hyps {
        let key = normalize_hygiene_ident(bname);
        if !seen_keys.insert(key.clone()) {
            continue;
        }
        let b_list = before_by_key.get(&key).cloned().unwrap_or_default();
        let a_list = after_by_key.get(&key).cloned().unwrap_or_default();
        let common = b_list.len().min(a_list.len());
        for idx in 0..common {
            if b_list[idx].1 != a_list[idx].1 {
                lines.push(format!(
                    "~ {pref}{} : {}",
                    a_list[idx].0,
                    format_modified_rhs(&b_list[idx].1, &a_list[idx].1)
                ));
                *modified += 1;
            }
        }
        for extra_b in &b_list[common..] {
            lines.push(format!("- {pref}{} : {}", extra_b.0, compact_long_span(&extra_b.1)));
            *removed += 1;
        }
        for extra_a in &a_list[common..] {
            if !skip_added.contains(&(key.clone(), extra_a.0.clone(), extra_a.1.clone())) {
                pending_added.push((pref.to_string(), extra_a.0.clone(), extra_a.1.clone()));
            }
        }
    }

    for (aname, aty) in after_hyps {
        let key = normalize_hygiene_ident(aname);
        if seen_keys.contains(&key) {
            continue;
        }
        if !skip_added.contains(&(key, aname.clone(), aty.clone())) {
            pending_added.push((pref.to_string(), aname.clone(), aty.clone()));
        }
    }
    push_added_hyps(&pending_added, lines, added);
}

// ============================================================================
// Per-`(file, decl)` Session Goal-State Tracker for Automatic Sequential Diffs
// ============================================================================

static SESSION_GOAL_TRACKER: OnceLock<Mutex<HashMap<(PathBuf, String), String>>> = OnceLock::new();

fn canonical_decl_tracker_key(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
) -> (PathBuf, String) {
    let resolved = if file.is_relative() {
        project_dir
            .map(|pd| pd.join(file))
            .unwrap_or_else(|| file.to_path_buf())
    } else {
        file.to_path_buf()
    };
    let canon = resolved.canonicalize().unwrap_or(resolved);
    let d = decl
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("<file>")
        .to_string();
    (canon, d)
}

/// Resolve the prior goal state (`explicit_prior_goals` if provided, else the session's last
/// recorded open goal state for `(file, decl)`), compute [`ProofStateDiff`] against `current_goals`,
/// and update the session tracker (`current_goals` when `Some`, or clear when `ok == true`).
pub fn record_and_diff_session_goals(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
    explicit_prior_goals: Option<&str>,
    current_goals: Option<&str>,
    step_ok: bool,
) -> Option<ProofStateDiff> {
    let key = canonical_decl_tracker_key(file, decl, project_dir);
    let tracker = SESSION_GOAL_TRACKER.get_or_init(|| Mutex::new(HashMap::new()));
    let prior_owned: Option<String> = if let Some(exp) = explicit_prior_goals.filter(|s| !s.trim().is_empty()) {
        Some(exp.to_string())
    } else if let Ok(guard) = tracker.lock() {
        guard.get(&key).cloned()
    } else {
        None
    };

    let diff = prior_owned.as_deref().and_then(|prior| {
        if step_ok {
            compute_proof_state_diff(prior, None)
        } else if let Some(cur) = current_goals.filter(|s| !s.trim().is_empty()) {
            compute_proof_state_diff(prior, Some(cur))
        } else {
            None
        }
    });

    if let Ok(mut guard) = tracker.lock() {
        if step_ok {
            guard.remove(&key);
        } else if let Some(cur) = current_goals.filter(|s| !s.trim().is_empty()) {
            if guard.len() >= 2048 {
                guard.clear();
            }
            guard.insert(key, cur.to_string());
        }
    }
    diff
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn untouched_sibling_cannot_hide_a_new_binder() {
        for tag in ["other", "inr"] {
            let other = format!("case {tag}\nn : Nat\nk : Nat\n⊢ Goal1");
            let before = format!("n : Nat\nh : Nat ⊕ Nat\n⊢ Goal0\n\n{other}");
            let after = format!("case inl\nn : Nat\nk : Nat\n⊢ Goal0\n\ncase inr\nn : Nat\nk : Nat\n⊢ Goal0\n\n{other}");
            let d = compute_proof_state_diff(&before, Some(&after)).unwrap();
            assert_eq!(d.added, 3, "{:?}", d.lines);
            assert!(d.lines.iter().any(|l| l == "+ [case inr] k : Nat"));
        }
    }

    #[test]
    fn repeated_binders_keep_their_counts() {
        let d = compute_proof_state_diff(
            "h : Nat\n⊢ P",
            Some("case a\nh : Nat\nh : Nat\n⊢ P\n\ncase b\nh : Nat\nh : Nat\n⊢ Q"),
        ).unwrap();
        assert_eq!(d.added, 3, "{:?}", d.lines);
        assert!(d.lines.iter().any(|l| l == "+ [case a, b] h : Nat"));
        let d = compute_proof_state_diff(
            "⊢ P", Some("case a\nh : Nat\n⊢ P\n\ncase a\nh : Nat\n⊢ Q"),
        ).unwrap();
        assert_eq!(d.added, 3);
        assert!(!d.compact.contains("case a, a"));
    }

    #[test]
    fn aligned_change_is_not_also_a_grouped_addition() {
        let d = compute_proof_state_diff(
            "h : OldTy\n⊢ P",
            Some("case true\nh : NewTy\n⊢ P\n\ncase false\nh : NewTy\n⊢ Q"),
        ).unwrap();
        assert_eq!(d.modified, 1);
        assert!(d.lines.iter().any(|l| l.starts_with("~ [case true] h :")));
        assert!(!d.lines.iter().any(|l| l.starts_with("+ [case true") && l.contains("h :")));
        assert!(d.lines.iter().any(|l| l == "+ [case false] h : NewTy"));
    }

    #[test]
    fn test_proof_state_diff_add_remove_modify_hygiene_and_subgoal_ops_under_1ms() {
        let before = "\
n m : Nat
h_unused : True
h_eq : n + 0 = m
x✝¹ : Nat
⊢ a + b + 0 = c";

        let after = "\
n m : Nat
h_eq : n = m
x✝² : Nat
h_pos : 0 < n
⊢ a + b = c";

        let t0 = Instant::now();
        for _ in 0..100 {
            let _ = compute_proof_state_diff(before, Some(after)).unwrap();
        }
        let per_100_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let budget_ms = if cfg!(debug_assertions) { 250.0 } else { 25.0 };
        assert!(
            per_100_ms < budget_ms,
            "100 proof-state diffs should complete in well under {budget_ms}ms (took {per_100_ms:.2}ms)"
        );

        let diff = compute_proof_state_diff(before, Some(after)).unwrap();
        assert_eq!(diff.before_goals, 1);
        assert_eq!(diff.after_goals, 1);
        assert_eq!(diff.removed, 1);
        assert_eq!(diff.added, 1);
        assert_eq!(diff.modified, 2);
        assert!(diff.compact.contains("- h_unused : True"), "{}", diff.compact);
        assert!(
            diff.compact.contains("~ h_eq : n + 0 = m ⇒ n = m"),
            "{}",
            diff.compact
        );
        assert!(diff.compact.contains("+ h_pos : 0 < n"), "{}", diff.compact);
        assert!(
            diff.compact.contains("~ ⊢ a + b + 0 = c ⇒ a + b = c"),
            "{}",
            diff.compact
        );
        // Hygiene dagger renumbering `x✝¹` -> `x✝²` with identical type `Nat` must NOT churn!
        assert!(
            !diff.compact.contains("x✝"),
            "hygiene dagger renumbering should not produce churn: {}",
            diff.compact
        );

        // Multi-goal induction split (`1 -> 2` goals) followed by closing `case zero` (`2 -> 1` goal)
        // followed by closing the proof (`1 -> 0` goals).
        let g0 = "n m : Nat\n⊢ n + m = m + n";
        let g_split = "\
case zero
m : Nat
⊢ 0 + m = m + 0

case succ
n m : Nat
ih : n + m = m + n
⊢ n + 1 + m = m + (n + 1)";
        let d_open = compute_proof_state_diff(g0, Some(g_split)).unwrap();
        assert_eq!(d_open.opened_goals, 1);
        assert!(
            d_open.compact.contains("+ [case succ] ih : n + m = m + n"),
            "{}",
            d_open.compact
        );
        assert!(
            d_open
                .compact
                .contains("+ [case succ] ⊢ n + 1 + m = m + (n + 1)"),
            "{}",
            d_open.compact
        );

        let g_after_zero = "\
case succ
n m : Nat
ih : n + m = m + n
⊢ n + 1 + m = m + (n + 1)";
        let d_close_one = compute_proof_state_diff(g_split, Some(g_after_zero)).unwrap();
        assert_eq!(d_close_one.closed_goals, 1);
        assert!(
            d_close_one
                .compact
                .contains("- [case zero] ⊢ 0 + m = m + 0"),
            "{}",
            d_close_one.compact
        );

        let d_done = compute_proof_state_diff(g_after_zero, None).unwrap();
        assert_eq!(d_done.after_goals, 0);
        assert_eq!(d_done.closed_goals, 1);
        assert!(
            d_done
                .compact
                .contains("- [case succ] ⊢ n + 1 + m = m + (n + 1)"),
            "{}",
            d_done.compact
        );
    }

    #[test]
    fn compacts_long_rhs_and_preserves_after_verbatim() {
        let before = "\
xs : List Nat
⊢ List.map (fun x => x + 1) (xs ++ ys) = List.map (fun x => x + 1) xs ++ List.map (fun x => x + 1) ys";
        let after = "\
xs : List Nat
⊢ List.map (fun x => x + 1) xs ++ List.map (fun x => x + 1) ys = List.map (fun x => x + 1) xs ++ List.map (fun x => x + 1) ys";
        let d = compute_proof_state_diff(before, Some(after)).unwrap();
        assert_eq!(d.modified, 1);
        assert!(
            d.compact.contains("… "),
            "expected shared-token elision in before RHS: {}",
            d.compact
        );
        let after_tgt = "List.map (fun x => x + 1) xs ++ List.map (fun x => x + 1) ys = List.map (fun x => x + 1) xs ++ List.map (fun x => x + 1) ys";
        assert!(
            d.compact.contains(&format!("⇒ {after_tgt}")),
            "after expression must stay verbatim: {}",
            d.compact
        );
        assert!(d.compact.len() < before.len() + after.len());
    }

    #[test]
    fn suppresses_ancestor_hyps_and_groups_sibling_cases() {
        let before = "\
case root
xs : List Nat
h_len : xs.length > 0
⊢ List.reverse (xs ++ [1]) = [1] ++ List.reverse xs";
        let after = "\
case root.nil
xs : List Nat
h_len : xs.length > 0
k : Nat
⊢ List.reverse [1] = [1]

case root.cons
xs : List Nat
h_len : xs.length > 0
k : Nat
head : Nat
tail : List Nat
⊢ List.reverse (head :: tail ++ [1]) = [1] ++ List.reverse (head :: tail)";
        let d = compute_proof_state_diff(before, Some(after)).unwrap();
        assert_eq!(d.closed_goals, 0);
        assert_eq!(d.opened_goals, 1);
        assert!(
            !d.compact.contains("xs :") && !d.compact.contains("h_len :"),
            "inherited ancestor hyps should be suppressed: {}",
            d.compact
        );
        assert!(
            d.compact.contains("+ [case root.nil, root.cons] k : Nat"),
            "expected sibling case grouping for shared new hyp `k`: {}",
            d.compact
        );
        assert!(
            d.compact.contains("+ [case root.cons] head : Nat"),
            "{}",
            d.compact
        );
    }

    #[test]
    fn coalesces_same_type_binders_losslessly() {
        let before = "⊢ a + b + c = c + b + a";
        let after = "\
a : Nat
b : Nat
c : Nat
⊢ a + b + c = c + b + a";
        let d = compute_proof_state_diff(before, Some(after)).unwrap();
        assert_eq!(d.added, 3);
        assert!(
            d.compact.contains("+ a b c : Nat"),
            "expected coalesced same-type binder line: {}",
            d.compact
        );
        // Stripping `+ ` from coalesced hypothesis line must round-trip via parse_lean_goal_blocks.
        let reconstructed = d
            .compact
            .lines()
            .filter_map(|l| l.strip_prefix("+ "))
            .collect::<Vec<_>>()
            .join("\n")
            + "\n⊢ a + b + c = c + b + a";
        let parsed_orig = parse_lean_goal_blocks(after);
        let parsed_rt = parse_lean_goal_blocks(&reconstructed);
        assert_eq!(parsed_orig, parsed_rt);
    }

    #[test]
    fn six_turn_trace_achieves_over_35_percent_token_compaction() {
        let base_hyps = "\
xs : List Nat
ys : List Nat
zs : List Nat
ws : List Nat
h_len : xs.length + ys.length = zs.length + ws.length
h_nodup : xs.Nodup ∧ ys.Nodup
h_bound : xs.length ≤ ws.length + zs.length
h_wf : ∀ z, z ∈ zs → z ∈ xs ∨ z ∈ ys";
        let t0 = format!(
            "{base_hyps}\n⊢ List.map (fun x => x + 1) (xs ++ ys) ++ List.map (fun z => z + 1) zs = List.map (fun x => x + 1) xs ++ List.map (fun y => y + 1) ys ++ List.map (fun z => z + 1) zs"
        );
        let t1 = format!(
            "{base_hyps}\nh_nonempty : zs.length > 0\n⊢ List.map (fun x => x + 1) xs ++ List.map (fun y => y + 1) ys ++ List.map (fun z => z + 1) zs = List.map (fun x => x + 1) xs ++ List.map (fun y => y + 1) ys ++ List.map (fun z => z + 1) zs"
        );
        let t2 = format!(
            "\
case nil
{base_hyps}
h_nonempty : zs.length > 0
n : Nat
⊢ List.map (fun y => y + 1) ys ++ List.map (fun z => z + 1) zs = List.map (fun y => y + 1) ys ++ List.map (fun z => z + 1) zs

case cons
{base_hyps}
h_nonempty : zs.length > 0
n : Nat
hd : Nat
tl : List Nat
⊢ hd + 1 :: (List.map (fun y => y + 1) tl ++ List.map (fun z => z + 1) zs) = hd + 1 :: (List.map (fun y => y + 1) tl ++ List.map (fun z => z + 1) zs)"
        );
        let t3 = format!(
            "\
case nil
{base_hyps}
h_nonempty : zs.length > 0
n : Nat
h_nil_step : ys.length = zs.length
⊢ List.map (fun y => y + 1) ys ++ List.map (fun z => z + 1) zs = List.map (fun y => y + 1) ys ++ List.map (fun z => z + 1) zs

case cons
{base_hyps}
h_nonempty : zs.length > 0
n : Nat
hd : Nat
tl : List Nat
ih : List.map (fun y => y + 1) tl = List.map (fun y => y + 1) tl
⊢ List.map (fun y => y + 1) tl ++ List.map (fun z => z + 1) zs = List.map (fun y => y + 1) tl ++ List.map (fun z => z + 1) zs"
        );
        let t4 = format!(
            "\
case cons
{base_hyps}
h_nonempty : zs.length > 0
n : Nat
hd : Nat
tl : List Nat
ih : List.map (fun y => y + 1) tl = List.map (fun y => y + 1) tl
h_tail : tl.length < ys.length
⊢ List.map (fun y => y + 1) tl ++ List.map (fun z => z + 1) zs = List.map (fun y => y + 1) tl ++ List.map (fun z => z + 1) zs"
        );
        let t5 = format!(
            "\
case cons
{base_hyps}
h_nonempty : zs.length > 0
n : Nat
hd : Nat
tl : List Nat
ih : List.map (fun y => y + 1) tl = List.map (fun y => y + 1) tl
h_tail : tl.length < ys.length
h_done : ys.length = tl.length
⊢ List.map (fun z => z + 1) zs = List.map (fun z => z + 1) zs"
        );
        let turns = [t0, t1, t2, t3, t4, t5];
        let mut raw_tokens = 0usize;
        let mut diff_tokens = 0usize;
        for w in turns.windows(2) {
            raw_tokens += w[1].split_whitespace().count();
            let d = compute_proof_state_diff(&w[0], Some(&w[1])).unwrap();
            diff_tokens += d.compact.split_whitespace().count();
        }
        let reduction_pct = 100.0 * (raw_tokens as f64 - diff_tokens as f64) / raw_tokens as f64;
        assert!(
            reduction_pct >= 35.0,
            "expected >= 35% token reduction, got {reduction_pct:.1}% ({diff_tokens} vs {raw_tokens})"
        );
    }
}
