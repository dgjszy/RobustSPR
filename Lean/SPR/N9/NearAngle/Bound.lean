import SPR.N9.NearAngle.Compare

/-!
# Pay for the same slope with the two admissible weights
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem shareZ_pos : 0 < V.shareZ :=
  add_pos V.z_pos (mul_pos (sub_pos.mpr V.shareA_lt) V.mp)

theorem shareRatio_pos : 0 < V.shareRatio :=
  lt_of_lt_of_le (div_pos V.shareZ_pos (add_pos V.z_pos (mul_pos V.shareB_pos V.mp)))
    (le_max_left _ _)

namespace Raised
variable {V : View} {s : ℝ} (H : V.Raised s)
include H

theorem priceX : V.shareB * V.m < V.leftX s := by
  have he := (mul_lt_of_lt_one_left (sub_pos.mpr V.oneK) V.shareA_lt).trans
    (sub_lt_sub_right (V.kY.trans V.Yγ) 1)
  unfold leftX
  linarith only [H.toSecant.pair_price,he]

theorem priceZ : V.shareA * V.m < V.target s V.v :=
  (mul_lt_mul_of_pos_left (sub_lt_sub_right V.nY V.v) V.shareA_pos).trans H.toSecant.early_read

theorem x_pos : 0 < V.leftX s := (mul_pos V.shareB_pos V.mp).trans H.priceX

theorem z_bound : V.leftZ s ≤ V.shareZ := by
  have h := H.priceZ
  unfold shareZ leftZ z m
  unfold m at h
  linarith only [h,V.γn]

theorem both : V.leftZ s + (V.shareA + V.shareB - 1) * V.m ≤ V.leftX s := by
  have hv := H.toSecant.early_read
  have ht := H.toSecant.pair_price
  unfold leftZ leftX m
  unfold m at ht
  linarith only [hv,ht,mul_pos V.shareA_pos (sub_pos.mpr V.kY)]

theorem ratio_bound : V.leftZ s ≤ V.shareRatio * V.leftX s := by
  unfold shareRatio
  rcases le_total 1 (V.shareA + V.shareB) with h | h
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) H.x_pos.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos V.z_pos (mul_pos V.shareB_pos V.mp))]
    have hh := mul_le_mul_of_nonneg_right H.z_bound (mul_nonneg (sub_nonneg.mpr h) V.mp.le)
    have hx := mul_le_mul_of_nonneg_left H.both V.shareZ_pos.le
    unfold shareZ at hh hx ⊢
    linarith only [hh,hx]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) H.x_pos.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ V.shareB_pos]
    linarith only [mul_le_mul_of_nonneg_left H.both V.shareB_pos.le,
      mul_le_mul_of_nonneg_left H.priceX.le (sub_nonneg.mpr h)]

end Raised

end SPR.N9.FreeRate.View
end
