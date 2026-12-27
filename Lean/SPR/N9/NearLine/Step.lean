import SPR.N9.NearLine.FlatBounds

/-!
# Transfer the seventh reading to n by a strict comparison of pole distances
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem flat_step :
    V.step * (V.flat V.p - V.flat V.y) < V.flat V.p - V.flat V.n := by
  have h₁ : (V.δ - V.n) / (V.δ - V.y) < (V.p - V.n) / (V.p - V.y) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr V.yδ) (sub_pos.mpr V.yp)]
    linarith only [mul_pos (sub_pos.mpr V.ny) (sub_pos.mpr V.pδ)]
  have h₂ : (V.y - V.k) / (V.n - V.k) < (V.y - V.h) / (V.n - V.h) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr V.kn) (sub_pos.mpr V.hn)]
    linarith only [mul_pos (sub_pos.mpr V.ny) (sub_pos.mpr V.kh)]
  rw [V.flat_diff V.hy V.yl,V.flat_diff V.hn V.nl,mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (div_pos V.mass_flat_pos (sub_pos.mpr V.hP))
  have hh := mul_lt_mul_of_pos h₁ h₂ (div_pos (sub_pos.mpr V.nδ) (sub_pos.mpr V.yδ))
    (div_pos (sub_pos.mpr V.hy) (sub_pos.mpr V.hn))
  have h₃ := sub_pos.mpr V.yp
  have h₄ := sub_pos.mpr V.hy
  refine (mul_lt_mul_of_pos_right hh (div_pos h₃ h₄)).trans_eq ?_
  field_simp

theorem Secant.cost_flat {V : View} (H : V.Secant 0) :
    (V.δ - V.n) * V.chargeFlat < V.flat V.p - V.flat V.n := by
  have ha := sub_pos.mpr (V.A1.trans V.oneY)
  have hn := sub_pos.mpr V.kn
  have he := V.pay_pos
  have hy := V.y_pos
  have hk := sub_pos.mpr V.ky
  have hd := sub_pos.mpr V.yδ
  have h₀ := (div_lt_div_of_pos_left (mul_pos V.Yp V.Ωp) V.γp
    (V.γn.trans V.ny)).trans H.late_flat
  have hw := V.angle_large (V.A1.trans (V.δ1.trans V.δq))
  have h₁ : V.N * V.odd V.y * (V.y - V.A) * (V.δ - V.y) / (V.y - V.k) / V.y < V.flat V.p - V.flat V.y := by
    have ht := (le_mul_of_one_le_left (by positivity) hw.le).trans H.seventh
    apply (div_le_div_of_nonneg_right ht hy.le).trans_lt
    conv_rhs => rhs; rw [flat,sub_div]
    linarith only [h₀]
  have hi := V.high_y V.mp.le (le_max_right _ _)
  have hz : V.chargeFlat = V.high V.m / V.n := by
    unfold chargeFlat high atN E z
    have hz := V.z_pos
    have h := V.n_pos
    field_simp
  rw [hz]
  refine lt_trans (mul_lt_mul_of_pos_left hi (sub_pos.mpr V.nδ)) ?_
  refine lt_trans ?_ V.flat_step
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left h₁ V.stepPos)
  unfold step
  field_simp

end SPR.N9.FreeRate.View
end
