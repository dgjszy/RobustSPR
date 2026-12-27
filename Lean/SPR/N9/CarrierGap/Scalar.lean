import SPR.N9.NewtonBound.Physical
import SPR.N9.TerminalGap.Region

/-!
# A projection using just six marks, six weak roots and two bounds

Two necessary inequalities use the same ratio. There is no cone
or interpolation remainder in the final test.
-/
namespace SPR.N9.CarrierGap
noncomputable section
open NewtonBound SPR.N8 Polynomial
variable {p q h t F C d R b e : ℝ}

theorem project (hf : 0 < F) (hw : Window p q h t C F (F * d))
    (hc : C < F * R) (hd : d < e) (hb : poles p q t ≤ b) :
    1 < R ∧ min 0 (1 / (h - t) - 2 / t - b) * (R - 1) < e := by
  have hr : 1 < R := by
    apply lt_of_mul_lt_mul_left _ hf.le
    rw [mul_one]
    exact hw.below.trans hc
  refine ⟨hr, ?_⟩
  have hh := hw.below
  apply lt_of_mul_lt_mul_left _ hf.le
  have hu := (mul_le_mul_of_nonneg_right (sub_le_sub_left hb (1 / (h - t) - 2 / t))
    (sub_nonneg.mpr hh.le)).trans hw.lower
  rcases le_total 0 (1 / (h - t) - 2 / t - b) with ha|ha
  · rw [min_eq_left ha, zero_mul, mul_zero]
    exact lt_of_le_of_lt ((mul_nonneg ha (sub_nonneg.mpr hh.le)).trans hu)
      (mul_lt_mul_of_pos_left hd hf)
  · rw [min_eq_right ha]
    linarith only [mul_le_mul_of_nonpos_left hc.le ha, hu, mul_lt_mul_of_pos_left hd hf]

def highRate (s v c d j t p q : ℝ) :=
  CrossedPrice.weight c d s v t + 4 / t - 1 / (j - t) + poles p q t

theorem rate_test {s u v c j a b : ℝ} {W : ℝ[X]} (hw : Middle.Width W)
    (ht : 0 < t) (hs : s < u) (hu : u < t) (hj : t < j) (ha : j ≤ a)
    (hb : j ≤ b) (hp : a ≤ p) (hq : b ≤ q) :
    poles p q t ≤ poles a b t ∧
    NewtonBound.slope c d u v j p q W t < highRate s v c d j t a b := by
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (sub_pos.mpr (hj.trans_le ha)) (sub_le_sub_right hp t)
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (sub_pos.mpr (hj.trans_le hb)) (sub_le_sub_right hq t)
  have h₃ := one_div_lt_one_div_of_lt (sub_pos.mpr hu) (sub_lt_sub_left hs t)
  have H : poles p q t ≤ poles a b t := add_le_add h₁ h₂
  refine ⟨H, ?_⟩
  unfold NewtonBound.slope highRate CrossedPrice.weight
  linarith only [h₃, H, FreePin.Layout.raw_cap hw ht]

end
end SPR.N9.CarrierGap
