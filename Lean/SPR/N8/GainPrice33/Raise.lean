import SPR.N8.GainPrice33.BasicPrice

/-!
# Raising both bounds to the actual last - root reserve
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem raise {a x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (h : R.m * (R.C ^ 2 + R.cut * x) ≤ a * (R.C ^ 2 + x)) :
    R.m * (R.C ^ 2 + R.cut * y) ≤ a * (R.C ^ 2 + y) := by
  have hc := sq_pos_of_pos H.Cp
  have he : R.m * R.cut ≤ a := by
    apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hc hx)
    linarith only [h, mul_pos (mul_pos H.mp hc) (sub_pos.mpr H.cut_lt)]
  linarith only [h, mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hy)]

theorem need_lower (b : Bool) {h m : ℝ} (hp : 0 < h) (hh : h < 1)
    (hle : h * R.m ≤ R.H * m) (hw : h ≥ R.H) (he : R.Need h m b) :
    R.Need R.H R.m b := by
  have hs : 0 ≤ squareCost h := by unfold squareCost;positivity
  apply H.raise hs (sq_le hw hh)
  have ha := mul_le_mul_of_nonneg_right hle
    (add_nonneg (sq_nonneg R.C) (mul_nonneg H.cut_pos hs))
  have hb := mul_le_mul_of_nonneg_left he H.Hp.le
  have h₀ := mul_le_mul_of_nonneg_left (H.pay_le b H.Hp hw)
    (mul_nonneg (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) H.Dp) H.Hp) hp).le
      (add_nonneg (sq_nonneg R.C) hs))
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha, hb, h₀]

theorem pay_far (b : Bool) (hz : R.z < 1 / 3) (hu : 3 / 8 ≤ R.D) :
    1 ≤ 4 * R.D * R.pay b R.H := by
  cases b
  · simp only [pay, Bool.false_eq_true, if_false, ← mul_div_assoc, mul_one]
    rw [le_div_iff₀ (add_pos one_pos (mul_pos H.Dp (add_pos H.zp H.Hp)))]
    linarith only [hu, mul_lt_mul_of_pos_left hz H.Dp, mul_lt_mul_of_pos_left H.H_lt H.Dp]
  · simp only [pay, if_true, ← mul_div_assoc]
    rw [le_div_iff₀ H.δp]
    have he : R.δ = R.n + R.D := by unfold D;ring
    linarith only [he, hu, mul_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr H.n1).le, H.n1]

theorem need_far (b : Bool) (hz : R.z < 1 / 3) (hu : 3 / 8 ≤ R.D) :
    R.Need R.H R.m b := by
  have he : R.m ≤ 4 * R.D * R.H * R.pay b R.H := by
    linarith only [H.mH, mul_le_mul_of_nonneg_left (H.pay_far b hz hu) H.Hp.le]
  apply H.raise (le_refl 0) (by unfold squareCost;positivity)
  simpa using mul_le_mul_of_nonneg_right he (sq_nonneg R.C)

end Valid

end
end SPR.N8.Tail33
