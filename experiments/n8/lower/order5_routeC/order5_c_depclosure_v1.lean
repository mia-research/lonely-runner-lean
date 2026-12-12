import LonelyRunner.LRC.Spec.OrderFiveRouteCN
import LonelyRunner.LRC.Spec.OrderFiveNativeN
/-! Dependency closure of the route C order-five theorems (log E1065).
Route B names (`certA`, `certB`, `first_window_sorted`, the `OrderFiveNative` module) are also forbidden.
Walks `getUsedConstantsAsSet` transitively (all constants, not only axioms).
(1) pattern hits: constant names containing any of the listed substrings (the definition
    `LRC.SpecN.ExistenceAtN` and the native theorem itself are expected hits);
(2) the exact forbidden names, each reported present/absent. -/
open Lean Elab Command
partial def closureOf (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[n]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet.toList do
        if !seen.contains d then stack := stack.push d
  return seen
def hit (c : Name) : Bool :=
  let s := c.toString
  ["existenceAtN", "ExistenceAtN", "five_first_isolation", "target_forms_agree", "intLRC", "Bienia",
   "lonelyRunnerAtN", "RealTransferN", "OrderFiveN.", "OrderSevenN", "certA", "certB", "OrderFiveNative"].any
    fun p => (s.splitOn p).length > 1
def forbidden : List Name :=
  [`LRC.OrderFiveN.existenceAtN_five, `LRC.SpecN.existenceAtN_four,
   `LRC.SpecN.OrderFivePlace.five_first_isolation, `LRC.SpecN.target_forms_agree,
   `LRC.OrderFiveN.lonelyRunnerAtN_five, `LRC.SpecN.OrderFiveCells.certA,
   `LRC.SpecN.OrderFiveCells.certB, `LRC.SpecN.OrderFiveNative.first_window_sorted]
run_cmd do
  let env ← getEnv
  for f in forbidden do
    logInfo m!"forbidden name {f} exists in environment: {(env.find? f).isSome}"
  for n in [`LRC.SpecN.OrderFiveActual.lonelyRunnerAtN_five_C,
            `LRC.SpecN.OrderFiveActual.existenceAtN_five_C,
            `LRC.SpecN.OrderFiveActual.cascade_landed,
            `LRC.SpecN.OrderFiveActual.landed_sorted,
            `LRC.SpecN.OrderFiveActual.treeN30_40, `LRC.SpecN.OrderFiveActual.widthWA] do
    let s := closureOf env n
    let bad := s.toList.filter hit
    let forb := forbidden.filter s.contains
    logInfo m!"{n}: {s.toList.length} constants; pattern hits {bad}; forbidden names in closure {forb}"
