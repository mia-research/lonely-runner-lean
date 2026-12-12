import LonelyRunner.LRC.Spec.OrderFourRegionsN
/-! Does the dependency closure of each named theorem contain `four_stops_within_three_moves`? -/
open Lean Elab Command in
partial def usesConst (target : Name) (root : Name) : CommandElabM Bool := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if c == target then return true
    match env.find? c with
    | some ci =>
      for d in ci.getUsedConstantsAsSet.toList do
        unless seen.contains d do stack := stack.push d
    | none => pure ()
  return false

open Lean Elab Command in
elab "#check_uses " t:ident r:ident : command => do
  let b ← usesConst t.getId r.getId
  logInfo m!"{r.getId} uses {t.getId}: {b}"

#check_uses TerminationFour.four_stops_within_three_moves LRC.SpecN.OrderFourRegions.chain_places
#check_uses TerminationFour.four_stops_within_three_moves LRC.SpecN.OrderFourRegions.chain_places_general
#check_uses TerminationFour.four_stops_within_three_moves LRC.SpecN.OrderFourRegions.chain_two_general
#check_uses TerminationFour.four_stops_within_three_moves LRC.SpecN.OrderFourRegions.row_srs
#check_uses TerminationFour.four_stops_within_three_moves LRC.SpecN.OrderFourWords.word_set
