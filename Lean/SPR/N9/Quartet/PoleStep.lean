import Mathlib.Tactic

/-!
# A two-node comparison for the reciprocal pole product
-/

namespace SPR.N9.Quartet

noncomputable section


theorem pole_step {s u v d c h : ℝ} (hv : 0 < v) (hu : v < u)
    (hc : 0 < c) (hd : c < d) (hs : v < s) (ht : s < 1)
    (hh : h = s + 2 * (u - v) + d) (hu' : u < 1) (hc' : c < 1) :
    1 - h < (1 - s) * (((1 - u) / (1 - v)) ^ 2 * (1 - c)) := by
  have hp := sub_pos.mpr (hu.trans hu')
  have ha := sub_pos.mpr ht
  have hz : 0 < 2 * (u - v) + d := by linarith only [hu,hc,hd]
  have h₁ : 1 - (2 * (u - v) + d) / (1 - v) < ((1 - u) / (1 - v)) ^ 2 * (1 - c) := by
    have h₂ : 1 - 2 * (u - v) / (1 - v) ≤ ((1 - u) / (1 - v)) ^ 2 := by
      field_simp
      linarith only [sq_nonneg (u - v)]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr hc').le)
    field_simp
    linarith only [hd,mul_pos hc (sub_pos.mpr hu),mul_pos hv hc]
  refine lt_trans ?_ (mul_lt_mul_of_pos_left h₁ ha)
  field_simp
  rw [hh]
  linarith only [mul_pos (sub_pos.mpr hs) hz]

end
end SPR.N9.Quartet

