import SPR.N9.Across45.Price

/-!
# One test point and a quadratic bound on the last contact
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

/-- Clearing the probe distance g by multiplication keeps all comparisons strict. -/
theorem ten_aux {A D H g : ℝ} (hD : 0 < D) (hd : D < A) (hh : D < H)
    (hg : 0 < g) (hv : 10*H*A*g ≤ (H-D)*(A-D)*D) :
    2*g < H-D ∧ 8*H*g*(D+g)*(A+g) ≤ (H-D-2*g)*(A-D)*D*(D+2*g) := by
  have ha := hD.trans hd
  have he := hD.trans hh
  have hi : 10*g < H-D := by
    apply lt_of_mul_lt_mul_left _ (mul_pos ha hD).le
    linarith only [hv,mul_pos (mul_pos (sub_pos.mpr hh) hD) hD,
      mul_pos (mul_pos (sub_pos.mpr hh) ha) hg]
  have hj : 10*g < D := by
    apply lt_of_mul_lt_mul_left _ (mul_pos he ha).le
    linarith only [hv,mul_pos (mul_pos (sub_pos.mpr hh) hD) hD,
      mul_pos (mul_pos ha hD) hD]
  refine ⟨by linarith only [hi,hg],?_⟩
  have hk : 10*H*g ≤ (H-D)*D := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hv,mul_pos (mul_pos (sub_pos.mpr hh) hD) hD]
  have hw := mul_nonneg (sub_nonneg.mpr hv) (add_pos hD (mul_pos (by norm_num : (0:ℝ)<2) hg)).le
  linarith only [hw,mul_nonneg (sub_nonneg.mpr hk) (mul_pos ha hg).le,
    mul_pos (mul_pos (mul_pos he hg) hg) (sub_pos.mpr (show g < A by linarith only [hg,hj,hd])),
    mul_pos (mul_pos (mul_pos he hg) hg) ha,
    mul_pos (mul_pos (mul_pos he hg) hg) (sub_pos.mpr hd),
    mul_pos (mul_pos (mul_pos hg hD) hD) (add_pos hD (mul_pos (by norm_num : (0:ℝ)<2) hg)),
    mul_pos (mul_pos (mul_pos ha hg) hg) (sub_pos.mpr hh)]

end
end SPR.N9.Across45.Layout
