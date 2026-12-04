import Fresh.BandNoCarve

namespace Fresh.ObligationAudit

open Fresh.Certs Fresh.BandNoCarve

/-- Testing for a clear point tests the semantic band obligation. -/
theorem bandCertData_iff_clear :
    BandCertData ↔ ∀ g : Fin 7 → ℝ, BandRange g → BandClearPoint g := by
  constructor
  · intro h g hrange
    exact clearPoint_of_bandCert (h g hrange)
  · intro h g hrange
    obtain ⟨s, hs1, hs15, hw, hc⟩ := h g hrange
    have hgap := fun i => (clearAt_R_iff (g i) s).mp (hc i)
    rcases hw with hs7 | hs9
    · choose j hj using hgap
      refine Or.inl ⟨⟨g, g, s, j, hs1, hs7, fun _ => le_rfl, ?_⟩,
        fun _ => ⟨le_rfl, le_rfl⟩⟩
      intro i
      simpa only [mul_comm] using (hj i : _ ∧ _)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs9, hs15, hgap⟩)))

#print axioms bandCertData_iff_clear

end Fresh.ObligationAudit

-- Audit metadata only; original source bytes above are unchanged.
open Lean Elab Command
#check Fresh.ObligationAudit.bandCertData_iff_clear
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    if n.toString.startsWith "Fresh." then
      liftIO <| IO.println ("AUDIT_IMPORT " ++ (Json.mkObj [("module", toJson n.toString)]).compress)
