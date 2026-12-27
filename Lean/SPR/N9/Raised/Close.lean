import SPR.N9.Raised.Pull

/-!
# The common projected gain lies below μ, independently of the terminal toll
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Raised
variable (P : Data)

theorem Up.gain {P : Data} (u : P.Up) : P.Y < P.μ := by
  by_contra! h
  rcases u.g.ends P.crude (P.ra.trans P.ab).le with ha|ha
  · apply u.window.clash false
    · rw [P.readV]
      exact u.psi_neg h
    rw [P.readL]
    apply u.theta_neg le_rfl P.cDp _ ha
    rw [add_zero,P.cD_eq]
  apply u.window.clash true
  · rw [P.readV]
    exact u.psi_neg h
  rw [P.readR]
  apply u.theta_neg P.bp.le one_pos _ ha
  rw [one_mul]
  exact add_le_add_left P.reach_q P.b

/-- Equation (1671) includes a variable leading coefficient in the reversed direction. -/
theorem Ridge.gain_lt {P : Data} (g : P.Ridge) : P.Y < P.μ := by
  rcases le_or_gt (P.M P.q) 1 with h|h
  · exact g.quiet h
  exact Up.gain ⟨g,h⟩

theorem Tests.gain_lt {P : Data} (g : P.Tests) : P.Y < P.μ := g.ridge.gain_lt

end
end SPR.N9.Plane.Data
