import SPR.N9.Quartet.Separation

/-!
# Both repayments at the earlier odd reading use the same scale
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem outside_U : (1 + 4 * L.v * I.j) * L.U L.m < L.m ^ 2 := by
  have hz := add_pos zero_lt_one (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) L.vpos) I.jp)
  linarith only [mul_lt_mul_of_pos_left I.j_step L.mpos,
    mul_lt_mul_of_pos_left (early_U L) hz]

theorem taxes : I.tax * (L.U L.m * I.b L.p) * I.e < (1 + L.W.coeff 4) * L.m ^ 2 := by
  have hb := mul_pos I.bp I.ep
  have hp := mul_pos (L.late L.vm) hb
  have hh : I.q * (1 + 4 * L.v * I.j) * L.U L.m < I.q * L.m ^ 2 := by
    linarith only [mul_lt_mul_of_pos_left I.outside_U I.qp]
  rw [←I.shift]
  unfold tax
  linarith only [mul_lt_mul_of_pos_right I.gap_pos hp,mul_lt_mul_of_pos_right hh hb]

theorem charge_small : I.charge * (L.U L.m * I.b L.p) * I.e < L.m ^ 2 := by
  have ht : I.charge * (1 + L.W.coeff 4) ≤ I.tax := (le_div_iff₀ ζp).mp (min_le_right ..)
  apply lt_of_mul_lt_mul_left _ (ζp (L := L)).le
  linarith only [I.taxes,mul_le_mul_of_nonneg_right ht
    (mul_pos (mul_pos (L.late L.vm) I.bp) I.ep).le]

theorem read_mean :
    4 * I.loss * L.m ^ 2 * I.e < L.degreeMean * I.delta := by
  have h₀ := mul_lt_mul_of_pos_right I.weighted I.ep
  have h : L.W.eval L.m = I.delta * (L.U L.m * I.b L.p) :=
    (div_mul_cancel₀ _ (mul_pos (L.late L.vm) I.bp).ne').symm
  rw [h] at h₀
  apply lt_of_mul_lt_mul_left _ (mul_pos (ζp (L := L)) (sq_pos_of_pos L.mpos)).le
  linarith only [h₀,mul_le_mul_of_nonneg_right I.taxes.le (mul_nonneg L.range.1 I.dp.le)]

theorem defect_bound : 4 * I.defect * L.m ^ 2 < L.degreeMean * (1 + I.q) := by
  have hr : I.r < 1 := I.relative.trans ((div_lt_one L.pp).mpr L.mp)
  have hh : I.delta < I.e * (1 + I.q) := by
    rw [I.delta_eq]
    linarith only [hr,I.qp]
  have h := I.read_mean
  unfold loss at h
  apply lt_of_mul_lt_mul_right _ I.ep.le
  linarith only [h,mul_le_mul_of_nonneg_left hh.le L.range.1,
    mul_pos (mul_pos I.load_pos (sq_pos_of_pos L.mpos)) I.ep]

end Plot

end
end SPR.N9.Quartet

