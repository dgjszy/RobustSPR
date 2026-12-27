import Mathlib.Tactic

/-!
# An elementary upper bound on a circle reading

Two divisions by the leading squared norm are handled by the separate
lower bounds w ≤ f and w² ≤ fh.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

private theorem root_le {b s z : ℝ} (hb : 0 < b) (hz : 0 ≤ z) (he : b ^ 2 + s ^ 2 = b ^ 2 *
      (1 + z)) :
    Real.sqrt (b ^ 2 + s ^ 2) ≤ b * (1 + z / 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),he]
  linarith only [sq_nonneg (b*z)]

set_option maxHeartbeats 500000 in
-- Retain the common factor b⁴ f²(b²+h²) until the last comparison.
theorem circle_estimate {b s w f h z v H D A C : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hw : 0 < w) (hf : w < f)
    (hz : 0 ≤ z) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hs : b ^ 2 + s ^ 2 = b ^ 2 * (1 + z)) (ht : b ^ 2 + s ^ 2 = w ^ 2 * v)
    (hl : w ^ 2 < f * h) (hu : H ≤ b ^ 4 * A) (hm : 2 * D ≤ f * C)
    (he : b ^ 4 * (b ^ 2 + f ^ 2) * (b ^ 2 + h ^ 2) ≤ H * (b ^ 2 + s ^ 2) * (b ^ 2 + h ^ 2) +
      2 * D * b * Real.sqrt (b ^ 2 + h ^ 2) * (b ^ 2 + s ^ 2) ^ 2 * Real.sqrt (b ^ 2 + s ^ 2)) :
    1 < v * (A + C * (1 + z) * (1 + z / 2)) := by
  have fp := hw.trans hf
  have hv : 0 < v := pos_of_mul_pos_right (ht ▸ (show 0 < b^2+s^2 by positivity))
    (sq_nonneg _)
  let r := Real.sqrt (b^2+h^2)
  have hr : h ≤ r := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg b]
  have hp := hh.trans_le hr
  have hr' : r*r = b^2+h^2 := (pow_two _).symm.trans (Real.sq_sqrt (by positivity))
  let J := b^4*f^2*(b^2+h^2)
  have h₁ : H*(b^2+s^2)*(b^2+h^2) ≤ J*(v*A) := by
    rw [ht]
    have p := mul_le_mul hu (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hw.le hf.le 2) hv.le) (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ b^2+h^2)).trans ?_
    unfold J
    exact le_of_eq (by ring)
  have h₂ : 2*D*b*r*(b^2+s^2)^2*Real.sqrt (b^2+s^2) ≤ J*(v*(C*(1+z)*(1+z/2))) := by
    have ht' : (b^2+s^2)^2 = (b^2*(1+z))*(w^2*v) := by rw [← hs,← ht,sq]
    rw [ht']
    have hg := hl.le.trans (mul_le_mul_of_nonneg_left hr fp.le)
    have p := mul_le_mul (mul_le_mul_of_nonneg_right hm
      (show 0 ≤ b*r*(b^2*(1+z)) by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_right hg hv.le) (root_le hb hz hs)
        (by positivity) (by positivity)) (by positivity) (by positivity)
    unfold J
    convert p using 1
    · ac_rfl
    · conv_lhs => rw [← hr']
      ring
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ J by unfold J; positivity)
  rw [mul_one,mul_add v,mul_add]
  refine lt_of_lt_of_le ?_ (he.trans (add_le_add h₁ h₂))
  unfold J
  gcongr
  exact lt_add_of_pos_left _ (sq_pos_of_pos hb)

end
end SPR.N8.Vertical
