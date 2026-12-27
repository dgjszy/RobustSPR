import SPR.N8.GainPrice33.BasicPrice

/-!
# Monotonicity by a divided difference above one third
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

omit H in
private theorem paired {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x < 1) (hy' : y < 1) :
    x * y * (2 - x - y) ≤ 8 / 27 := by
  have ht : 0 < 2 - x - y := by linarith only [hx', hy']
  linarith only [mul_nonneg (sq_nonneg (x - y)) ht.le,
    mul_nonneg (sq_nonneg (3 * (x + y) - 4)) (show 0 ≤ 3 * (x + y) + 2 by positivity)]

theorem divided (hz : 1 / 3 ≤ R.z) (x y : ℝ) :
    8 * R.D / 27 ≤ 4 * R.C ^ 2 + x ^ 2 + x * y + y ^ 2 - 2 * (x + y) + 1 := by
  have he : R.C = R.z + R.D := R.gain_C.symm
  rw [he]
  linarith only [sq_nonneg (3 * (x + y) - 4), sq_nonneg (x - y),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1 / 3) hz,
    mul_le_mul_of_nonneg_right hz H.Dp.le, H.Dp, sq_nonneg R.D]

theorem increasing (b : Bool) (hz : 1 / 3 ≤ R.z) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    x * R.pay b x * (R.C ^ 2 + squareCost x) ≤ y * R.pay b y * (R.C ^ 2 + squareCost y) := by
  have h₁ := H.divided hz x y
  have hd := H.Dp
  have hz' := H.zp
  have hy' := hx.trans_le hxy
  have h₂ := mul_le_mul_of_nonneg_left (paired hx hy' (hxy.trans_lt hy) hy) hd.le
  have h₃ : 0 ≤ 4 * R.C ^ 2 + x ^ 2 + x * y + y ^ 2 - 2 * (x + y) + 1 :=
    le_trans (by positivity) h₁
  cases b
  · simp only [pay, Bool.false_eq_true, if_false, squareCost]
    field_simp
    have h₄ := mul_nonneg (mul_pos hd hz').le h₃
    have h₅ : 0 ≤ (1 + R.D * R.z) * (4 * R.C ^ 2 + x ^ 2 + x * y + y ^ 2 - 2 * (x + y) + 1) -
        R.D * x * y * (2 - x - y) := by linarith only [h₁, h₂, h₄]
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) h₅]
  · simp only [pay, if_true, squareCost]
    have hn := H.np
    have he := H.δp
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) h₃]

end Valid

end
end SPR.N8.Tail33
