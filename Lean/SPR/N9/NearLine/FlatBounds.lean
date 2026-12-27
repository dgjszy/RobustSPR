import SPR.N9.NearLine.Flat
import SPR.N9.NearLine.Payments

/-!
# Three of the four constraints on the one-pole function
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

namespace Secant
variable {V : View} (H : V.Secant 0)
include H

theorem low_flat : V.flat V.v < V.Ω := by
  have hu := (one_lt_div (sub_pos.mpr V.Av)).mpr (sub_lt_sub_left V.iA V.v)
  have hy := sub_pos.mpr (V.v1.trans V.nY)
  have he := (lt_mul_of_one_lt_left (mul_pos hy V.Ωp) hu)
  rw [flat,div_lt_iff₀ V.vp]
  linarith only [he,H.first]

theorem high_flat : V.Ω + V.m * V.bidFlat < V.flat 1 := by
  have h₀ := sub_pos.mpr V.Ω1
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub_left V.iA.le 1) V.pay_one.le
  have hu := (mul_le_mul_of_nonneg_right ha h₀.le).trans H.unit
  have he := mul_lt_mul_of_pos_right (V.rates V.mp.le (le_max_right _ _)).2.1 h₀
  have h₁ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (sub_lt_sub_right V.kY 1) h₀) V.z_pos
  have h₂ := mul_pos V.z_pos (sub_pos.mpr V.nY)
  rw [flat,div_one,bidFlat,← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ V.z_pos]
  unfold f
  unfold z at hu
  linarith only [he,h₁,h₂,hu]

theorem late_flat : V.Y * V.Ω / V.γ < V.flat V.p := by
  have hh := mul_lt_mul_of_pos_left
    (one_lt_mul_of_le_of_lt H.pay_p V.mark_p) (sub_pos.mpr V.γp')
  rw [mul_one] at hh
  have hy := V.Yp
  have ho := V.Ωp
  have he := V.ep
  have hop := V.Op
  have h₀ := sub_pos.mpr V.pN
  have hg := V.γp
  have hp := V.pp
  rw [flat,div_lt_div_iff₀ hg hp]
  apply lt_of_mul_lt_mul_right _ h₀.le
  unfold mark at hh
  field_simp at hh
  unfold reduced
  linear_combination hh + V.γ * V.N * V.adjust 0 V.p * V.row_p

end Secant

end SPR.N9.FreeRate.View
end
