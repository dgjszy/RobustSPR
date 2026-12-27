import SPR.N9.Quartet.Shares

/-!
# Charge the mean exponent of the very same odd width
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem enough : 4 * L.m < 3 * I.total := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨F⟩ := K.shape
  linarith only [I.sum_high,F.third,L.mp,L.mpos]

theorem weighted :
    4 * (1 + L.W.coeff 4) * I.loss * L.m ^ 4 < I.tax * (L.degreeMean * L.W.eval L.m) := by
  have hh : 4 * I.q * I.j * L.m < 3 * I.tax := by
    unfold tax
    linarith only [mul_lt_mul_of_pos_left I.enough (mul_pos I.qp I.jp),I.loss_pos]
  linarith only [mul_lt_mul_of_pos_right I.raised
      (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos L.mpos 4)),
    mul_le_mul_of_nonneg_right hh.le (mul_nonneg (pow_pos L.mpos 3).le (L.odd.coeff 3)),
    mul_le_mul_of_nonneg_left L.weighted I.tax_pos.le]

theorem d_small : I.defect < I.q := by
  have h := I.toll
  unfold loss at h
  linarith only [h,I.load_pos,mul_pos I.jp
    (add_pos zero_lt_one (mul_pos (mul_pos zero_lt_two (sub_pos.mpr L.vp)) I.qp))]

theorem shift :
    I.b L.p * I.e * I.q = 1 + L.W.coeff 4 := by
  have ht := sub_pos.mpr I.Ωp
  have hu := sub_pos.mpr I.pZ
  unfold b e q
  field_simp

theorem total_shift : I.j * I.W = 1 + L.p * I.j := by
  have hw := sub_pos.mpr I.pW
  unfold j
  field_simp
  ring

end Plot

end
end SPR.N9.Quartet

