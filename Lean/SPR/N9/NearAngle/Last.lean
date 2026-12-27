import SPR.N9.NearAngle.Raise
import SPR.N9.NearAngle.Scale

/-!
# The last true angle compared with the two price weights
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open NearTable

abbrev delay := 1 - V.i
theorem delay_pos : 0 < V.delay := sub_pos.mpr V.i_lt_one
theorem delay_gt : V.m < V.delay := sub_lt_sub_left (V.iA.trans V.Av) _
theorem iq : V.i < V.q := V.i_lt_one.trans V.q1
theorem Aq : V.A < V.q := V.A1.trans V.q1
theorem aq_pos : 0 < V.angle V.q := one_pos.trans (V.angle_large V.Aq)

theorem pay_angle :
    (V.β + V.T₀/V.q) * V.mainCost ≤ (V.q - V.i) * V.extraCost := by
  have h₁ : V.n + (V.δ - V.i) = V.n + V.width + V.delay := by unfold width delay; ring
  have h₂ : V.n - V.i = V.z + V.delay := by unfold z delay; ring
  have h₃ : V.δ - V.i = V.width + V.delay := by unfold width delay; ring
  have ha := V.budget_raised
  have hb := V.product_raised
  rw [h₁,h₂] at ha
  rw [h₁,h₂,h₃] at hb
  have hc := NearAngle.scale V.z_pos V.width_pos V.n_pos V.delay_pos V.tail_pos
    V.qp V.iq V.tail_ratio_eq rfl ha hb
  have hd := NearAngle.drop V.z_pos (sub_lt_sub_right V.nδ _) V.tail_pos
    V.mp V.delay_gt (sub_add_cancel V.n 1).symm
  have he : 0 < I₀ V.width V.tailRatio V.delay V.n (V.z + V.delay) := by
    have := V.width_pos
    have := V.tail_pos
    have := V.delay_pos
    have := V.n_pos
    have := V.z_pos
    unfold I₀
    positivity
  apply le_of_mul_le_mul_right _ he
  rw [mul_assoc,mul_comm V.mainCost,← mul_assoc,mul_assoc (V.q - V.i)]
  exact (mul_le_mul_of_nonneg_right hc V.priceMain.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr V.iq.le))

theorem angle_pay : V.shareA * (V.q - V.A) * V.angle V.q ≤ V.q - V.i := by
  have hp := V.qp
  have ha := sub_pos.mpr V.Aq
  have he := div_le_div_of_nonneg_left V.T_pos.le hp
    (show V.q ≤ V.q - V.α by linarith only [V.α0])
  have h := (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl V.β) he) V.priceMain.le).trans V.pay_angle
  rw [V.angle_eq V.Aq,shareA,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ V.total_pos]
  unfold totalCost
  rw [mul_add,mul_one,mul_assoc,mul_div_cancel₀ _ ha.ne']
  linarith only [h]

end SPR.N9.FreeRate.View
end
