    /// W1.5-CONE-FRESH (`Goal §3`): a Batteries `alias` names the constant it aliases, so the
    /// cone must keep a referenced alias together with its target and drop an unreferenced one
    /// with it. On a fresh tree the rendered cone is all Lean sees: an alias whose target the
    /// cone dropped used to fail with `Unknown constant`.
    #[test]
    fn w15_cone_fresh_alias_and_target_stay_together() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "w15_cone_fresh")?;
        fs::write(scratch.path.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            scratch.path.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"Cone\"\n",
        )?;
        // Core Lean has no `alias`; a macro of the same shape keeps the Lean-run fixtures
        // hermetic, while the cone models the command by its text, exactly as for Batteries'.
        let prelude = "syntax (name := aliasCmd) \"alias \" ident \" := \" ident : command\n\
                       macro_rules | `(alias $n:ident := $t:ident) => `(def $n:ident := $t:ident)\n";
        let mut store = TurboStore::open(Some(
            &scratch.path.join(format!("store_{}", crate::pack::next_tmp_id())),
        ))?;
        let file = scratch.path.join("Cone.lean");
        // (`prelude`d source, whether the cone keeps the alias and its target, whether a
        // Lean run on the cone must succeed).
        for (source, keeps, lean_ok) in [
            // A referenced alias keeps the alias command and the constant it names.
            (
                format!(
                    "{prelude}theorem dep_thm : True := trivial\nalias dep_alias := dep_thm\n\
                     theorem target : True := dep_alias\n"
                ),
                true,
                true,
            ),
            // The iff form defines both directions: referencing one keeps the target too.
            (
                "theorem iff_thm (p q : Prop) : p ↔ q := Iff.rfl\n\
                 alias ⟨fwd, rev⟩ := iff_thm\ntheorem target : True := fwd\n"
                    .to_string(),
                true,
                false,
            ),
            // An unreferenced alias is dropped with its target (the fresh-tree failure shape).
            (
                format!(
                    "{prelude}theorem dep_thm : True := trivial\nalias dep_alias := dep_thm\n\
                     theorem target : True := trivial\n"
                ),
                false,
                true,
            ),
            // The Batteries IsChain shape: the target's `by grind` keeps the registry's
            // providers while the alias of a plain theorem must not dangle.
            (
                format!(
                    "{prelude}@[grind =] theorem peer : 2 + 2 = 4 := rfl\n\
                     theorem dep_thm : True := trivial\nalias dep_alias := dep_thm\n\
                     theorem target : 2 + 2 = 4 := by grind\n"
                ),
                false,
                true,
            ),
        ] {
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "target")?
                .with_context(|| source.clone())?;
            let cone = build_cone_scoped_decl_audit_source(&source, &split.shards[idx]);
            assert_eq!(
                cone.contains("alias dep_alias") || cone.contains("alias ⟨fwd"),
                keeps,
                "{cone}"
            );
            assert_eq!(cone.contains("dep_thm") || cone.contains("iff_thm"), keeps, "{cone}");
            if keeps {
                assert!(cone.contains("theorem target"), "{cone}");
            }
            if lean_ok {
                fs::write(&file, &cone)?;
                let output = Command::new("lean")
                    .arg(&file)
                    .current_dir(&scratch.path)
                    .output()?;
                assert!(
                    output.status.success(),
                    "{cone}\n{}{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
            }
        }
        // The exact fresh-tree route, end to end on a fresh store: the unreferenced-alias
        // fixture verifies, and a `sorry` flipped into the target of a referenced alias fails
        // closed.
        for (source, ok) in [
            (
                format!(
                    "{prelude}theorem dep_thm : True := trivial\nalias dep_alias := dep_thm\n\
                     theorem target : True := trivial\n"
                ),
                true,
            ),
            (
                format!(
                    "{prelude}theorem dep_thm : True := sorry\nalias dep_alias := dep_thm\n\
                     theorem target : True := dep_alias\n"
                ),
                false,
            ),
        ] {
            fs::write(&file, &source)?;
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("target".into()),
                scratch.path.clone(),
            );
            assert_eq!(result.is_ok(), ok, "{source}{result:?}");
        }
        // Astra v1 P1 counterexamples:
        // 1. Self-named alias (`alias trivial := trivial`) must resolve its RHS against earlier
        //    declarations, not itself, so it keeps `A.trivial := sorry`.
        let self_shadow = "namespace A\ntheorem trivial : True := sorry\nnamespace B\n\
            alias trivial := trivial\ntheorem target : True := trivial\nend B\nend A\n";
        let cone = cone_for(self_shadow, "A.B.target")?;
        assert!(cone.contains("theorem trivial : True := sorry"), "{cone}");
        // 2. Namespace reachability prepass must include iff-alias directions (`open N` reaches
        //    `N.forward` and keeps `dirty`).
        let open_iff = "theorem dirty : True ↔ True := sorry\nnamespace N\n\
            alias ⟨forward, reverse⟩ := dirty\nend N\nopen N\n\
            theorem target : True := by\n  first | exact forward True.intro | exact True.intro\n";
        let cone = cone_for(open_iff, "target")?;
        assert!(cone.contains("theorem dirty : True ↔ True := sorry"), "{cone}");
        // 3. Guillemet ident with comma (`alias ⟨«left,right», rev⟩ := dirty`) parses atomically
        //    and keeps `dirty`, while unsupported/partial forms widen to the whole module.
        let guil = "theorem dirty : True ↔ True := sorry\n\
            alias ⟨«left,right», rev⟩ := dirty\n\
            theorem target : True := «left,right» True.intro\n";
        let cone = cone_for(guil, "target")?;
        assert!(cone.contains("theorem dirty : True ↔ True := sorry"), "{cone}");
        let malformed = "theorem dirty : True ↔ True := sorry\n\
            alias ⟨fwd, ⟩ := dirty\n\
            theorem target : True := trivial\n";
        assert_eq!(cone_for(malformed, "target")?, malformed);
        // Astra v2 P1 counterexamples: compact `alias⟨...⟩` segmentation and multi-alias lines.
        let compact = "theorem prev : True := trivial\ntheorem dirty : True ↔ True := sorry\n\
            alias⟨forward, reverse⟩ := dirty\n\
            theorem target : True := forward True.intro\n";
        let cone = cone_for(compact, "target")?;
        assert!(cone.contains("theorem dirty : True ↔ True := sorry"), "{cone}");
        let multi = "theorem dirty : True := sorry\n\
            alias unused := True.intro alias live := dirty\n\
            theorem target : True := live\n";
        assert_eq!(cone_for(multi, "target")?, multi);
        // Astra v3 P1 counterexamples: multiline bare `alias\n` and same-line trailing alias.
        let multiline = "theorem prev : True := trivial\ntheorem dirty : True := sorry\n\
            alias\n  live := dirty\ntheorem target : True := live\n";
        let cone = cone_for(multiline, "target")?;
        assert!(cone.contains("theorem dirty : True := sorry"), "{cone}");
        let trailing = "theorem dirty : True := sorry\n\
            theorem prev : True := trivial alias live := dirty\n\
            theorem target : True := live\n";
        assert_eq!(cone_for(trailing, "target")?, trailing);
        // Astra v4 P1 counterexample: unmodeled custom attribute on `alias` widens fail-closed.
        let custom_attr = "theorem dirty : True := sorry\n\
            @[my_rules] alias live := dirty\n\
            theorem target : True := trivial\n";
        assert_eq!(cone_for(custom_attr, "target")?, custom_attr);
        let sym_attr = "theorem dirty : True := sorry\n\
            @[%%] alias live := dirty\n\
            theorem target : True := trivial\n";
        assert_eq!(cone_for(sym_attr, "target")?, sym_attr);
        scratch.remove()?;
        Ok(())
    }
