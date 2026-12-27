import SPR.N9.NearAngle.Bound

/-!
# Use p<δ once on each side of the same weighted sum
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem raise_first :
    (V.p - 1) * (V.δ - V.v) < (V.δ - 1) * (V.p - V.v) := by
  linarith only [mul_pos (sub_pos.mpr V.pδ) (sub_pos.mpr V.v1)]

theorem raise_second :
    (V.p - V.n) * (V.δ - V.v) < (V.δ - V.n) * (V.p - V.v) := by
  linarith only [mul_pos (sub_pos.mpr V.pδ)
    (sub_pos.mpr (V.v1.trans (V.oneK.trans V.kn)))]

namespace Raised
variable {V : View} {s : ℝ} (H : V.Raised s)
include H

theorem from_one :
    (V.h - 1) * (V.δ - V.v) * (V.q - V.v) <
      (V.h - V.v) * V.shareRatio * (V.δ - 1) * (V.q - 1) := by
  have hv := sub_pos.mpr V.vh
  have h₁ := sub_pos.mpr V.p1
  have h₂ := sub_pos.mpr V.q1
  have ha : (V.h - 1) * ((V.p - V.v) * (V.q - V.v)) <
      (V.h - V.v) * V.shareRatio * ((V.p - 1) * (V.q - 1)) := by
    apply lt_of_mul_lt_mul_right _ H.x_pos.le
    have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.ratio_bound hv.le)
      (mul_pos h₁ h₂).le
    linarith only [H.first,hr]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr V.vp'.le)
  have hd := sub_pos.mpr V.vδ
  linarith only [mul_lt_mul_of_pos_right ha hd,mul_lt_mul_of_pos_right V.raise_first
    (mul_pos (mul_pos hv V.shareRatio_pos) h₂)]

theorem from_y :
    (V.n - V.h) * V.factorY * (V.δ - V.v) * (V.q - V.v) <
      (V.h - V.v) * V.shareZ * (V.q - V.n) := by
  have hn := sub_pos.mpr V.np'
  have h₁ := sub_pos.mpr V.vh
  have h₂ := sub_pos.mpr V.vq
  have hp := sub_pos.mpr V.vp'
  have ha := (mul_lt_mul_of_pos_right H.toSecant.seventh_bound (mul_pos hp h₂)).trans H.second
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.z_bound h₁.le)
    (sub_nonneg.mpr V.yq.le)
  have ht := mul_lt_mul_of_pos_left (sub_lt_sub_left V.ny V.q) (mul_pos h₁ V.shareZ_pos)
  have hh := ha.trans (hb.trans_lt ht)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ hn] at hh
  apply lt_of_mul_lt_mul_right _ hn.le
  linarith only [hh,mul_lt_mul_of_pos_right V.raise_second
    (mul_pos (mul_pos (sub_pos.mpr V.hn) V.factor_pos) h₂)]

end Raised

end SPR.N9.FreeRate.View
end
