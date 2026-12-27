import SPR.General.ContactRows

/-!
# First loss in an ordinary octic interval family

The original failure assumption applies to independent closed intervals, including
degenerate ones. Midpoint contraction supplies a single stable failed box carrying
both a unit weak numerator and a positive dependence of its actual contact rows.
-/

namespace SPR.N8

open SPR.General

/-- The original octic problem, with exact numerator degree and the full real axis. -/
abbrev RobustSPRStatement : Prop := P 8

/-- A first-loss certificate for some stable failed octic box. -/
theorem firstLoss (hf : ¬ RobustSPRStatement) :
    ∃ K : Box 8, K.Stable ∧ ¬ K.HasSPR ∧ Nonempty K.ContactCertificate := by
  by_contra h
  apply hf
  intro K hs
  by_contra hk
  obtain ⟨r, hr, hr₁, hf', hc⟩ := K.first_loss_has_contactCertificate hs hk
  exact h ⟨_, K.contract_stable hs hr.le hr₁, hf', hc⟩

end SPR.N8
