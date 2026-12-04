import LonelyRunner.LRC.Spec.OrderSevenNativeN
import LonelyRunner.LRC.Spec.RealSevenN
import LonelyRunner.LRC.SmallN.IntLRC_7

-- Raw propositions: no project target abbreviation or certificate premise.
example : ∀ S : Finset ℝ, (∀ d ∈ S, 0 < d) → S.card ≤ 2 →
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (3 : ℝ)⁻¹ ≤ circDist (d*t) := @LRC.SpecN.existenceAtN_three
example : ∀ v : Fin 3 → ℝ, Function.Injective v → ∀ k : Fin 3,
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 3, i ≠ k →
      (3 : ℝ)⁻¹ ≤ circDist (v i*t-v k*t) := @LRC.SpecN.lonelyRunnerAtN_three
-- Arrival follows through the existing equivalence, in the existence-to-arrival direction.
example : LRC.SpecN.ExistenceAtN_cascade 3 := by
  letI : Fact (2 ≤ 3) := ⟨by decide⟩
  exact (LRC.SpecN.target_forms_agree (n := 3)).mp LRC.SpecN.existenceAtN_three

-- Raw propositions: no project target abbreviation or certificate premise.
example : ∀ S : Finset ℝ, (∀ d ∈ S, 0 < d) → S.card ≤ 3 →
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (4 : ℝ)⁻¹ ≤ circDist (d*t) := @LRC.SpecN.existenceAtN_four
example : ∀ v : Fin 4 → ℝ, Function.Injective v → ∀ k : Fin 4,
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 4, i ≠ k →
      (4 : ℝ)⁻¹ ≤ circDist (v i*t-v k*t) := @LRC.SpecN.lonelyRunnerAtN_four
-- Arrival follows through the existing equivalence, in the existence-to-arrival direction.
example : LRC.SpecN.ExistenceAtN_cascade 4 := by
  letI : Fact (2 ≤ 4) := ⟨by decide⟩
  exact (LRC.SpecN.target_forms_agree (n := 4)).mp LRC.SpecN.existenceAtN_four

-- Raw propositions: no project target abbreviation or certificate premise.
example : ∀ S : Finset ℝ, (∀ d ∈ S, 0 < d) → S.card ≤ 4 →
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (5 : ℝ)⁻¹ ≤ circDist (d*t) := @LRC.OrderFiveN.existenceAtN_five
example : ∀ v : Fin 5 → ℝ, Function.Injective v → ∀ k : Fin 5,
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 5, i ≠ k →
      (5 : ℝ)⁻¹ ≤ circDist (v i*t-v k*t) := @LRC.OrderFiveN.lonelyRunnerAtN_five
-- Arrival follows through the existing equivalence, in the existence-to-arrival direction.
example : LRC.SpecN.ExistenceAtN_cascade 5 := by
  letI : Fact (2 ≤ 5) := ⟨by decide⟩
  exact (LRC.SpecN.target_forms_agree (n := 5)).mp LRC.OrderFiveN.existenceAtN_five

-- Raw propositions: no project target abbreviation or certificate premise.
example : ∀ S : Finset ℝ, (∀ d ∈ S, 0 < d) → S.card ≤ 5 →
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (6 : ℝ)⁻¹ ≤ circDist (d*t) := @LRC.OrderSixN.existenceAtN_six
example : ∀ v : Fin 6 → ℝ, Function.Injective v → ∀ k : Fin 6,
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 6, i ≠ k →
      (6 : ℝ)⁻¹ ≤ circDist (v i*t-v k*t) := @LRC.OrderSixN.lonelyRunnerAtN_six
-- Arrival follows through the existing equivalence, in the existence-to-arrival direction.
example : LRC.SpecN.ExistenceAtN_cascade 6 := by
  letI : Fact (2 ≤ 6) := ⟨by decide⟩
  exact (LRC.SpecN.target_forms_agree (n := 6)).mp LRC.OrderSixN.existenceAtN_six

-- Raw propositions: no project target abbreviation or certificate premise.
example : ∀ S : Finset ℝ, (∀ d ∈ S, 0 < d) → S.card ≤ 6 →
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (7 : ℝ)⁻¹ ≤ circDist (d*t) := @LRC.OrderSevenNative.existenceAtN_seven
example : ∀ v : Fin 7 → ℝ, Function.Injective v → ∀ k : Fin 7,
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 7, i ≠ k →
      (7 : ℝ)⁻¹ ≤ circDist (v i*t-v k*t) := @LRC.OrderSevenNative.lonelyRunnerAtN_seven
-- Arrival follows through the existing equivalence, in the existence-to-arrival direction.
example : LRC.SpecN.ExistenceAtN_cascade 7 := by
  letI : Fact (2 ≤ 7) := ⟨by decide⟩
  exact (LRC.SpecN.target_forms_agree (n := 7)).mp LRC.OrderSevenNative.existenceAtN_seven

example : ∀ S : Finset ℝ, (∀ d ∈ S, 0 < d) → S.card ≤ 6 →
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (7 : ℝ)⁻¹ ≤ circDist (d*t) :=
  @LRC.OrderSevenN.existenceAtN_seven
example : ∀ v : Fin 7 → ℝ, Function.Injective v → ∀ k : Fin 7,
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 7, i ≠ k →
      (7 : ℝ)⁻¹ ≤ circDist (v i*t-v k*t) := @LRC.OrderSevenN.lonelyRunnerAtN_seven

#print axioms LRC.SpecN.existenceAtN_three
#print axioms LRC.SpecN.lonelyRunnerAtN_three
#print axioms LRC.SpecN.existenceAtN_four
#print axioms LRC.SpecN.lonelyRunnerAtN_four
#print axioms LRC.OrderFiveN.existenceAtN_five
#print axioms LRC.OrderFiveN.lonelyRunnerAtN_five
#print axioms LRC.OrderSixN.existenceAtN_six
#print axioms LRC.OrderSixN.lonelyRunnerAtN_six
#print axioms LRC.OrderSevenNative.existenceAtN_seven
#print axioms LRC.OrderSevenNative.lonelyRunnerAtN_seven
#print axioms LRC.OrderFiveN.lonely_five_nat
#print axioms LRC.OrderSixN.lonely_six_nat
#print axioms LRC.OrderSevenNative.lonely_seven_nat
#print axioms LRC.O7U5.absU5
#print axioms LRC.O7U5.absP1
#print axioms LRC.O7P2.absP2
#print axioms LRC.RealTransferN.existenceAtN_of_nat
#print axioms LRC.OrderSevenN.exists_merge_model_all
#print axioms LRC.SpecN.target_forms_agree
#print axioms LRC.OrderSevenN.lonely_seven_nat
#print axioms LRC.OrderSevenN.existenceAtN_seven
#print axioms LRC.OrderSevenN.lonelyRunnerAtN_seven

example : intLRC 3 := @intLRC_three
example : intLRC 4 := @intLRC_four
example : intLRC 5 := @intLRC_five
example : intLRC 6 := @intLRC_six
example : intLRC 7 := @intLRC_seven
#print axioms intLRC_three
#print axioms intLRC_four
#print axioms intLRC_five
#print axioms intLRC_six
#print axioms intLRC_seven

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let markers : Array String := #["LRC.VersionB.two_diffs", "MomentIterationN.VersionB.two_diffs", "MomentIterationN.FewDifferences.three_diffs_stop_within_three_moves", "LRC.SpecN.exists_lonely_of_card_le_three", "LRC.OrderFiveN.exists_fifth_shift", "LRC.OrderFiveN.lonely_five_nat", "LRC.OrderSixN.lonely6_of_lt", "LRC.S5Native.lonely_5_native", "LRC.S6Native.lonely_6_native", "LRC.S7Native.lonely_7_native", "LRC.S8Native.lonely_8_native", "LRC.OrderSixN.orbit_isolation_two_bhk", "LRC.O7All.gridG_all", "LRC.O7All.free_digit_gen", "LRC.O7U5.absU5", "LRC.O7U5.absP1", "LRC.O7P2.absP2", "LRC.RealTransferN.existenceAtN_of_nat", "LRC.OrderSevenN.exists_merge_model_all", "LRC.Stepping.lonely_of_model_many", "LRC.CascadeTransport.reading_at_exit", "LRC.CascadeTransport.return_lap_increases", "LRC.SymbolicWindowTransport.replacement_window_at_pinch", "LRC.Deformation.lonely_along_path", "LRC.OrderSevenN.bs_discrete_q"]
  let roots : Array Name := #[``LRC.SpecN.existenceAtN_three, ``LRC.SpecN.existenceAtN_four, ``LRC.OrderFiveN.existenceAtN_five, ``LRC.OrderSixN.existenceAtN_six, ``LRC.OrderSevenNative.existenceAtN_seven, ``LRC.OrderSevenNative.lonely_seven_nat, ``LRC.OrderSevenN.lonely_seven_nat, ``LRC.OrderSevenN.existenceAtN_seven, ``LRC.OrderSevenN.lonelyRunnerAtN_seven]
  let roots := roots ++ #[``intLRC_three, ``intLRC_four, ``intLRC_five, ``intLRC_six, ``intLRC_seven]
  let nativeRoots := roots.filter (fun n => n.toString.startsWith "LRC." && !(n.toString.startsWith "LRC.OrderSevenN."))
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    let all := deps.visited.toArray.qsort (fun a b => a.toString < b.toString)
    let strings : Std.HashSet String := all.foldl (fun acc n => acc.insert n.toString) {}
    let found := markers.filter strings.contains
    let forbidden := all.filter fun n =>
      let s := n.toString
      s.startsWith "intLRC_" || s.startsWith "LRC.SmallN." || s.startsWith "LRC.IntLRC" ||
        s.startsWith "IntLRC7BS." || s.startsWith "BHK." ||
        s == "LRC.OrderSevenN.lonely_seven_nat" ||
        s == "LRC.OrderSevenN.existenceAtN_seven" ||
        s == "LRC.OrderSevenN.lonelyRunnerAtN_seven"
    let native := nativeRoots.contains root
    if native && !forbidden.isEmpty then
      throwError "Forbidden native dependency for {root}: {forbidden}"
    let mut modules : Std.HashSet String := {}
    let mut lines : Array String := #[]
    for dep in all do
      let modName := match env.getModuleIdxFor? dep with
        | some i => env.allImportedModuleNames[i.toNat]!.toString
        | none => "<current>"
      if modName.startsWith "LonelyRunner." then
        modules := modules.insert modName
        lines := lines.push s!"{dep}	{modName}"
    liftIO <| IO.FS.writeFile
      (s!"experiments/nN/suspect_audit_2026_10_20/{root}.dependencies.tsv")
      (String.intercalate "\n" lines.toList ++ "\n")
    let oldModules := modules.toArray.filter (fun s => s.startsWith "LonelyRunner.LRC.SmallN.")
    if native && !oldModules.isEmpty then
      throwError "Legacy proof module in native dependency closure {root}: {oldModules}"
    let record := Json.mkObj [
      ("root", toJson root.toString), ("native_policy", toJson native),
      ("declarations", toJson all.size), ("local_declarations", toJson lines.size),
      ("local_modules", toJson (modules.toArray.qsort (· < ·))),
      ("mechanism_markers", toJson found),
      ("listed_classical_dependencies", toJson (forbidden.map Name.toString))]
    logInfo m!"AUDIT_JSON {record.compress}"
