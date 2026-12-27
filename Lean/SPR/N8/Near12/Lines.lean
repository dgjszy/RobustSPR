import SPR.N8.Near12.Product

/-!
# Each near - band numerator is a positive multiple of the desired margin
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem nL_eq {a : ℝ} (ha : 1 ≤ a) :
    R.nD a * R.nZ a - R.nL a = R.nD a * R.nZ a * R.R₁ a (R.top a) := by
  have ht := add_pos one_pos H.tp
  have hq := add_pos H.tp H.qp
  have hv := H.f_den
  have hp := one_pos.trans_le ha
  rw [Frame.R₁, mul_sub, mul_one, Frame.nL, Frame.nZ, H.nS_eq ha, H.I_eq, H.T_eq, Frame.b₀,
    H.f_eq, Frame.ω]
  congr 1
  field_simp

theorem line_left (h : R.p ≤ 3 / 2) :
    R.nA R.p - (1 + (2 * R.p - 2) * R.N) * R.nC R.p * (R.T - R.b₀) < 0 := by
  have ha := H.p1.le
  have hd := mul_pos (mul_pos (H.nSp ha le_rfl) (H.nDp ha)) H.Tbp
  have he := mul_lt_mul_of_pos_left (H.low_left (H.cap_both ha le_rfl) h) hd
  rw [H.nA_eq ha, H.nC_eq ha le_rfl, slope_eq]
  unfold Frame.top
  linarith only [he]

theorem line_right (h : R.p ≤ 3 / 2) :
    R.nS R.p * (R.nD R.p * R.nZ R.p - R.nL R.p) -
      (1 + (2 * R.p - 2) * R.N) * R.nC R.p * R.nZ R.p < 0 := by
  have ha := H.p1.le
  have hd := mul_pos (mul_pos (H.nSp ha le_rfl) (H.nDp ha)) (H.nZp ha)
  have he := mul_lt_mul_of_pos_left (H.low_right (H.cap_both ha le_rfl) h) hd
  rw [H.nL_eq ha, H.nC_eq ha le_rfl, slope_eq]
  unfold Frame.top
  linarith only [he]

theorem line_high (h : 3 / 2 ≤ R.p) :
    R.N * (R.T + R.b₀) * R.nA (3 / 2) - R.I * (R.N + R.T) * R.nC (3 / 2) * (R.T - R.b₀) < 0 := by
  have ha : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have ht : 0 < R.T + R.b₀ := H.Tsum.symm ▸ mul_pos H.Np (add_pos H.tp H.qp)
  have hd := mul_pos (mul_pos H.Np ht) (mul_pos (mul_pos (H.nSp ha h) (H.nDp ha)) H.Tbp)
  have he := mul_lt_mul_of_pos_left (H.high_left (H.cap_both ha h)) hd
  rw [H.nA_eq ha, H.nC_eq ha h, H.high_factor]
  unfold Frame.top
  linarith only [he]

end Valid

end
end SPR.N8.Head12
