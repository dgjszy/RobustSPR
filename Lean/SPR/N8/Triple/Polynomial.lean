import Mathlib.Tactic

/-!
# Positive polynomial for the case of a small intercept

The substitutions include ζ = 1 and w = 0. The cleared polynomial is
expanded only after canceling the positive denominators.
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

def lhs (T w z : ℝ) :=
  let A := z*T+65/64
  27 * A ^ 4 * (T - w) ^ 2 - z * ((3 * T - 2 * w) * A + T - w) ^ 3

set_option maxHeartbeats 1400000 in
-- Expand the polynomial only after clearing positive denominators.
private theorem orthant {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    0 < lhs (2 + x) (u / (1 + u)) (1 / (1 + y)) := by
  unfold lhs
  dsimp only
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem positive {T w z : ℝ} (ht : 2 ≤ T) (hw : 0 ≤ w) (hw' : w < 1)
    (hz : 0 < z) (hz' : z ≤ 1) : 0 < lhs T w z := by
  have hu := sub_pos.mpr hw'
  have h := orthant (sub_nonneg.mpr ht) (div_nonneg (sub_nonneg.mpr hz') hz.le)
    (div_nonneg hw hu.le)
  rw [show 2+(T-2) = T by ring,show 1/(1+(1-z)/z) = z by field_simp; ring,
    show w/(1-w)/(1+w/(1-w)) = w by
      have hh : 1+w/(1-w) = 1/(1-w) := by field_simp; ring
      rw [hh]
      field_simp] at h
  exact h

end
end SPR.N8.Triple
