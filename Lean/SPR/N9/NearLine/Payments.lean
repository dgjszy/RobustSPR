import SPR.N9.NearLine.Chord

/-!
# Three estimates for both affine denominators

Keep the factor v−i, the factor 1−i and the angle at q until the two
signs of the secant have been separated.
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

namespace Secant
variable {V : View} {s : ℝ} (H : V.Secant s)
include H

theorem first : (V.v - V.i) / (V.v - V.A) * (V.Y - V.v) * V.Ω < V.N * V.reduced s V.v := by
  have ha := sub_pos.mpr V.Av
  have hi := sub_pos.mpr (V.iA.trans V.Av)
  have hy := sub_pos.mpr (V.v1.trans V.nY)
  have hv := sub_pos.mpr V.vN
  have hn := V.Np
  have he : V.Ω * (V.N - V.v) < V.N * (V.e * (V.O - V.v)) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (V.discount V.vp.le) hn.le)
    linarith only [mul_pos V.vp (sub_pos.mpr (V.Nδ.trans V.δΩ))]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ ha]
  apply lt_of_mul_lt_mul_right _ hv.le
  have hb := mul_lt_mul_of_pos_left he (mul_pos hi hy)
  have hx := le_mul_of_one_le_left (lt_trans (mul_pos (mul_pos hi hy)
    (mul_pos V.Ωp hv)) hb).le H.pay_v
  unfold reduced
  linear_combination hb + hx - V.N * V.adjust s V.v * V.row_v

theorem unit : (1 - V.i) * (V.N * V.odd 1) * (V.Ω - 1) ≤ V.N * (-V.reduced s 1) * V.z := by
  have hi := sub_pos.mpr (V.iA.trans V.A1)
  have ho := sub_pos.mpr V.Ω1
  have hk := sub_pos.mpr V.oneK
  have hy := sub_pos.mpr V.nY
  have hp := V.pay_one
  have he := V.discount zero_le_one
  apply le_of_mul_le_mul_right _ hk
  apply le_trans (b := V.adjust s 1 * V.χ 1*
    ((1 - V.i) * (V.N * V.odd 1) * (V.e * (V.O - 1)) * (V.Y - 1)))
  · refine le_trans ?_ (le_mul_of_one_le_left (by have := ho.trans_le he; positivity) H.pay_one)
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (mul_pos hi hp).le)
      (sub_le_sub_right V.kY.le _) hk.le (by have := ho.trans_le he; positivity)
  · apply le_of_eq
    unfold reduced z
    linear_combination -V.N * V.adjust s 1 * V.row_one

theorem seventh :
    V.angle V.q * (V.N * V.odd V.y * (V.y - V.A) * (V.δ - V.y) / (V.y - V.k)) ≤
      V.N * V.reduced s V.y := by
  have ha := V.A1.trans V.oneY
  have hq := V.yp.trans V.pq
  have h₁ := V.angle_falls ha hq
  have h₂ := sub_pos.mpr V.ny
  have h₃ := sub_pos.mpr V.ky
  have h₄ := sub_pos.mpr V.yδ
  have h₅ := sub_pos.mpr ha
  have h₆ := V.pay_pos
  have hw : V.angle V.q * (V.y - V.n) ≤
      V.adjust s V.y * V.χ V.y * (V.angle V.y * (V.y - V.γ)) :=
    (mul_le_mul h₁.le (sub_le_sub_left V.γn.le _) h₂.le
      (one_pos.trans (V.angle_large ha)).le).trans
      (le_mul_of_one_le_left (mul_pos (one_pos.trans (V.angle_large ha))
        (sub_pos.mpr (V.γn.trans V.ny))).le H.pay_y)
  rw [← mul_div_assoc,div_le_iff₀ h₃]
  apply le_of_mul_le_mul_right _ h₂
  have hb := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ V.N * V.odd V.y * (V.y - V.A) * (V.δ - V.y) by positivity)
  unfold reduced
  linear_combination hb - V.N * V.adjust s V.y * V.row_y

end Secant

end SPR.N9.FreeRate.View
end
