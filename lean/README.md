# Lean 4 proofs

A separate formal check of the statements listed under "Formal verification" in the paper. No step of the printed proofs depends on these files.

Built with Lean `v4.37.0-rc2` and Mathlib commit `065b579eb34c2ff551de6ae0177932a0667ef550`.

To check: put these files at the root of a Lean project that depends on that Mathlib commit, and compile them in this order, writing each `.olean` to a folder on `LEAN_PATH`:

    SDefs SBasic SMain SReading
    LMono LUpper LDual LWords LWordsB LKernel LWalks LForm LPos LLimit LBump LLocal LMain LAxioms
    MDefs MMeans MMarg MStar MParties MAngle MFinal MGlue MTree MAxioms

For each file: `lake env lean -o <folder>/<File>.olean <File>.lean` (one to two minutes each). `LAxioms` and `MAxioms` print the axioms used, which should be only `propext`, `Classical.choice` and `Quot.sound`.

The definitions to read first are in `SDefs.lean`. Names: a *place* is a party, a *story* is a local hidden variable model (one joint distribution of all `2N` outcomes), a *table* is a behaviour, `askZ` and `askX v` are the effects of the two measurements, and `vstar N` (in `LMain.lean`) is the critical visibility.

| In the paper | In Lean | File |
|---|---|---|
| Theorem 1 | `tendsto_mul_vstar` | LMain |
| Theorem 1, lower bound | `stories_of_large` | LMain |
| Corollary on the number of parties | `corollary2_limit`, `corollary2_nonlocal` | MFinal |
| Corollary on other angles | `angle_lower`, `angle_upper`, `corollary3` | MAngle, MFinal |
| Lemma on the critical visibility | `hasStory_mono`, `vstar_isGreatest`, `vstar_succ_le` | LMono, MStar |
| Explicit local model | `one_story_exists` | SMain |
| Violation by a GHZ state | `angle_existsUnique`, `fail_above`, `vstar_le` | LUpper, LMain |
| Trees | `tree_story`, `forest_story` | MTree |
