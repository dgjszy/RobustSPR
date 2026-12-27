import SPR.N8.Turn11.Line

/-!
# Slope limits at the lower and upper contacts
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem turn_bound :
    D.turn ≤ D.M / (R.q * (R.q - D.c)) * ((D.w - D.c) / (R.p - D.c)) := by
  have hc := sub_pos.mpr D.cp'
  have hp := D.H.pp
  have he : D.coeff R.p ≤ (D.w - D.c) / (R.p - D.c) := by
    unfold coeff
    field_simp
    have hh := D.wi.trans (D.H.i1.trans D.H.p1)
    linarith only [mul_pos (sub_pos.mpr hh) (sub_pos.mpr D.cq)]
  have h := div_pos D.mp (mul_pos D.H.qp (sub_pos.mpr D.cq))
  rw [turn, D.slope_eq D.H.npt.le D.H.pq]
  exact max_le (mul_pos h (div_pos (sub_pos.mpr D.cw) hc)).le
    (mul_le_mul_of_nonneg_left he h.le)

theorem scale_bound : D.scale ≤ 1 + D.M / R.q := by
  have h := mul_le_mul_of_nonneg_left D.turn_bound (sub_pos.mpr D.H.γpt).le
  apply (add_le_add_right h (R.U R.q)).trans
  rw [D.early R.q (D.vn.trans D.H.nq).le]
  have hp := D.H.qp
  have ha := sub_pos.mpr D.cq
  have hb := sub_pos.mpr D.cp'
  have hm := D.mp
  field_simp
  linarith only [mul_pos hm (mul_pos (sub_pos.mpr D.cw) (sub_pos.mpr D.cγ))]

theorem atY : (1 - 2 * D.ε) * D.scale ≤ R.U R.y := by
  have h₁ := (le_div_iff₀ (sub_pos.mpr D.cq)).mp D.turn_limit
  have h₂ := D.slope_limit D.H.ny.le D.H.yq
  rw [slope, div_lt_div_iff₀ (sub_pos.mpr D.H.yq) (sub_pos.mpr D.cq)] at h₂
  have h₃ : R.U R.q - R.U R.y < D.ε := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr D.cq).le
    linarith only [h₂, mul_pos D.ep (sub_pos.mpr (D.cγ.trans D.H.γy))]
  have h₄ : D.scale - R.U R.q ≤ D.ε := by
    unfold scale
    linarith only [h₁, mul_nonneg (sub_pos.mpr D.H.pq).le D.turn_nn,
      mul_nonneg (sub_pos.mpr D.cγ).le D.turn_nn]
  linarith only [h₃, h₄, mul_pos D.ep (sub_pos.mpr D.scale_gt)]

end Tilt

end
end SPR.N8.Tail33
