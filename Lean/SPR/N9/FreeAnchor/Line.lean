import SPR.N9.FreeAnchor.Point

/-!
# A lower affine support through the last row gives an upper bound for its intercept
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem line_low {a b : ℝ} (ha : a ≤ V.τ * b) (hq : V.curve V.q = a + V.q * b)
    (ht : ∀ t ∈ [V.v,1,V.y,V.p], a + t * b ≤ V.curve t)
    (he : V.G * V.τ ≤ V.baseGain * a) : V.Low := by
  have hb : V.G ≤ V.baseGain * b := by
    apply le_of_mul_le_mul_right _ V.τp
    linarith only [he,mul_le_mul_of_nonneg_left ha V.base_pos.le]
  apply V.affine_low (sub_nonneg.mpr he) (sub_nonneg.mpr hb)
  · rw [graph,hq]
    ring
  · intro t hm
    rw [graph]
    linarith only [mul_le_mul_of_nonneg_left (ht t hm) V.base_pos.le]

theorem χ_zero (hu : V.u = 0) : V.χ 0 * V.i = V.A := by
  have he := V.row_u
  rw [hu] at he
  have hh : V.J 0 * V.N = V.Y * V.Ω := by
    have hn := V.Np
    have hd := V.dp
    have hj := V.jpos
    have ha := V.hp
    have hl := V.lp
    unfold J baseGain
    simp only [sub_zero]
    field_simp
  simp only [zero_sub,sub_zero] at he
  apply mul_right_cancel₀ (mul_pos V.Yp V.Ωp).ne'
  unfold Ω at hh ⊢
  linear_combination he + V.A * hh

theorem early_gain (hu : V.u = 0) : V.G * V.τ < V.baseGain * (V.U 0 * (-V.α)) := by
  have hi := V.ui
  rw [hu] at hi
  have hh : 1 < V.χ 0 := by
    apply lt_of_mul_lt_mul_right _ hi.le
    rw [V.χ_zero hu,one_mul]
    exact V.iA
  have hg : 0 < V.G := V.gain_pos _
  rw [χ,zero_add,zero_sub,one_lt_div (mul_pos hg V.τp),mul_assoc] at hh
  exact hh

end SPR.N9.FreeRate.View
end
