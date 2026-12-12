import LonelyRunner.LRC.Spec.OrderFiveWindowN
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
  ["existenceAtN", "ExistenceAtN", "five_first_isolation", "target_forms_agree", "intLRC", "Bienia"].any
    fun p => (s.splitOn p).length > 1
run_cmd do
  let env ← getEnv
  for n in [`LRC.SpecN.OrderFiveWindow.lands_at_place_five, `LRC.SpecN.OrderFiveWindow.window_of_place,
            `LRC.SpecN.OrderFiveWindow.third_iterate_lt, `LRC.SpecN.OrderFivePlace.five_first_isolation] do
    let s := closureOf env n
    let bad := s.toList.filter hit
    logInfo m!"{n}: {s.toList.length} constants; matches {bad}"
