/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. Both public theorems in `Solution.lean` (`Erdos320.erdos_320` and
   `Erdos320.erdos_320.variants.lower`) depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
2. `Challenge.lean` and `Solution.lean` share identical public definition blocks for
   `S`, `depth`, and `erdos_320.answer`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos320.erdos_320,
    ``Erdos320.erdos_320.variants.lower
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let defMarker := "  N / log N * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N"
  let chalTail := (chalSrc.splitOn "\nnamespace Erdos320\n").drop 1
  let solTail := (solSrc.splitOn "\nnamespace Erdos320\n").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean definition block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Definition marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `namespace Erdos320` block"

#check Erdos320.erdos_320
#check Erdos320.erdos_320.variants.lower
