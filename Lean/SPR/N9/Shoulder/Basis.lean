import SPR.N9.Shoulder.Tail
import SPR.N9.Shoulder.Product
import SPR.N9.Shoulder.Spread
import SPR.N9.ShortGap.Trial
import SPR.N8.Stack.Exclude

/-!
# The reciprocal terminal gap of the single physical model
-/

namespace SPR.N9.Shoulder

noncomputable section


open SPR.N8 SPR.N8.Stack
open ShortGap (rate Trial)

variable {A : Central.Data} (B : Model A)

theorem actual_rate : rate B.frame = B.X / (B.J - B.H) := by
  have hj := sub_pos.mpr B.hj'
  have hx := sub_pos.mpr B.xj'
  rw [rate,div_eq_div_iff (sub_pos.mpr B.frame.yt).ne' hj.ne',B.fy,B.fz]
  field_simp
  ring

theorem ratio : 1 / (1 + B.frame.z) = (B.J - B.X) / B.J := by
  have hj := B.jp
  have hx := sub_pos.mpr B.xj'
  rw [div_eq_div_iff (add_pos one_pos B.frame.zp).ne' hj.ne',B.fz]
  field_simp
  ring

theorem small (hh : ¬ B.area < (B.J - B.H) * B.D₀) : B.frame.m ≤ rate B.frame := by
  rw [actual_rate,B.fm,div_le_div_iff₀ B.area_pos (sub_pos.mpr B.hj')]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hh) B.Xp.le]

theorem mean : B.rad * (1 + (1 - B.frame.y) / (1 + B.frame.z)) ≤ B.Λ := by
  have hp := div_pos (sub_pos.mpr B.frame.yt) (add_pos one_pos B.frame.zp)
  apply (mul_le_mul_of_nonneg_right B.rj (add_pos one_pos hp).le).trans
  rw [← mul_one_div (1 - B.frame.y),ratio,B.fy]
  have hj := B.jp
  have hx := sub_pos.mpr B.xj'
  field_simp
  linarith only [B.gap]

theorem deposit :
    B.frame.I ≤ 4 * B.frame.s * (B.frame.V / (1 + (1 - B.frame.y) / (1 + B.frame.z))) ^ 2 := by
  have hh := B.Hp
  have hx := B.Xp
  have hf := B.fp
  have hi := B.ii
  have hr := B.rp
  let q := 1 + (1 - B.frame.y) / (1 + B.frame.z)
  have hp : 0 < q := add_pos one_pos
    (div_pos (sub_pos.mpr B.frame.yt) (add_pos one_pos B.frame.zp))
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hr hp).le (mean B) 2) (mul_pos (mul_pos hi hh) hx).le
  have hu : B.I * B.H * B.X * q ^ 2 < 4 * B.V ^ 2 * B.F := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg B.rad)
    rw [mul_pow] at ht
    linarith only [ht,B.deposit_bound]
  rw [B.fv]
  change B.I / B.F ≤ 4 * (B.X / B.H) * (B.V / B.X / q) ^ 2
  field_simp
  linarith only [hu]
end
end SPR.N9.Shoulder

