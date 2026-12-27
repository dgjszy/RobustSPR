import SPR.N9.Summit.Late

/-!
# The first upper even root pays for the first lower odd root
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem base_model : 1 < L.bill.X := by
  let T := L.frame
  have hb := L.rising_Y L.aB
  have hh := L.rising_Y L.aH
  have hp := Chart.pos_prod L.B1'.le L.H1'.le T.bp T.b1
  have h₁ := Chart.pos L.B1'.le T.bp T.b1
  have h₂ := Chart.pos L.H1'.le T.bp T.b1
  have hu {x : ℝ} (hx : 0 < x) : Chart.line x T.b < 1 :=
    sub_lt_self _ (mul_pos hx T.bp)
  change 1 < T.rise T.b ^ 4 / Chart.prod L.B₀ L.H₀ T.b
  rw [one_lt_div hp]
  have h : 1 < T.rise T.b := lt_add_of_pos_right _ (mul_pos T.dp T.bp)
  exact (mul_lt_one_of_nonneg_of_lt_one_right
    (mul_lt_one_of_nonneg_of_lt_one_right (sub_lt_self 1 T.bp).le h₁.le (hu hb)).le h₂.le
      (hu hh)).trans (one_lt_pow₀ h (by decide))

theorem price_low : L.bill.m < L.bill.b :=
  sub_lt_self _ (div_pos (mul_pos (sub_pos.mpr L.base_model) L.bill.dp) L.bill.inc)

theorem lower_unit : L.E₀ * L.bill.b < 1 := by
  have h : L.bill.b < L.affine L.η := L.affine_inc L.ρη
  rw [L.affine_inv] at h
  have ht := mul_lt_mul_of_pos_left h (L.rising_Y L.aη)
  rwa [mul_inv_cancel₀ (L.rising_Y L.aη).ne'] at ht

theorem v_unit :
    (L.E₀ - L.V) * L.bill.m < 1 - L.V * (L.bill.b - L.bill.e) := by
  have h := mul_lt_mul_of_pos_left L.price_low (sub_pos.mpr (L.VX.trans (L.XU.trans L.UE)))
  linarith only [h,L.lower_unit,mul_pos L.yv L.bill.ep]

end
end SPR.N9.Bend.Fan
