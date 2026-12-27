import SPR.N9.Jump.Angular
import SPR.N9.Jump.Rise
import SPR.N9.LowJet.Close

/-!
# Eliminate the entire lower half of the distance chart
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

namespace Tests
variable {P} (g : P.Tests)
include g

/-- Equations (1663)–(1666), using all three margins at once. -/
theorem big (h : P.h ≤ 1 / 2) (hp : 3 / 2 ≤ P.p) : False := by
  have r := g.inflate h hp
  apply (P.chart g h hp).exclude (P.j_neg r)
  · rw [P.gain_q]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr r.gain)
      (mul_pos (mul_pos (pow_pos P.jwp 2) P.Hp₀) P.tp₀)
  rw [P.phi_J g]
  have ht : 0 < P.tiltJ := by
    rw [P.tilt_eq]
    exact mul_pos (single P.tp P.t1 g.rho1.le) P.tp₀
  exact mul_neg_of_neg_of_pos (sub_neg.mpr r.angle)
    (mul_pos (mul_pos (mul_pos (pow_pos ht 2) (pow_pos P.jwp 3)) P.bp₀) P.Hp₀)

/-- Equation (1662). No upper bound on either original distance is assumed. -/
theorem high : 1 / 2 < P.h := by
  by_contra! h
  exact g.big h (g.large_p h).le
end Tests
end
end SPR.N9.Plane.Data
