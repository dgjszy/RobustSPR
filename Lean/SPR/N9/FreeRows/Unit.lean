import SPR.N9.FreeRows.Early

/-!
# Lower price at x with the full ordinary-width compensation
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem z_pos : 0 < V.n - 1 := sub_pos.mpr (V.oneK.trans V.kn)
theorem Ω1 : 1 < V.Ω := V.δ1.trans V.δΩ
theorem A1 : V.A < 1 := V.Av.trans V.v1
theorem pay_one : 0 < V.N * V.odd 1 := by
  rw [← V.rate_at 1 one_pos]
  exact V.pair.rate_pos one_pos

private theorem unit_charge (H : V.Low) :
    (1 - V.A) * (V.N * V.odd 1) * (V.Ω - 1) ≤ V.N * (-V.J 1) * (V.n - 1) := by
  have hχ := H.bound (by simp : (1 : ℝ) ∈ [V.v,1,V.y,V.p]) one_pos
  have hi := sub_pos.mpr (V.iA.trans V.A1)
  have ha := sub_pos.mpr V.A1
  have h₀ := sub_pos.mpr V.Ω1
  have hk := sub_pos.mpr V.oneK
  have hy := sub_pos.mpr V.nY
  have h₁ := V.pay_one
  have h₂ := V.discount zero_le_one
  apply le_of_mul_le_mul_right _ hk
  calc
    _ ≤ V.χ 1 * ((1 - V.i) * (V.N * V.odd 1) * (V.e * (V.O - 1)) * (V.Y - 1)) := by
      apply le_trans _ (le_mul_of_one_le_left
        (by have := h₀.trans_le h₂; positivity) hχ)
      exact mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_right (sub_le_sub_left V.iA.le _) h₁.le)
        h₂ h₀.le (mul_pos hi h₁).le)
        (sub_le_sub_right V.kY.le _) hk.le (by have := h₀.trans_le h₂; positivity)
    _ = _ := by linear_combination -V.N * V.row_one

theorem m_lower (H : V.Low) {T : ℝ} (hT : 0 ≤ T) (ht : T ≤ max V.τ V.m) :
    1 + V.m * bid 1 V.n V.m T 1 * (V.Ω - 1) / ((V.n - 1) * V.Ω) < V.M 1 := by
  have he := mul_lt_mul_of_pos_right (V.rates hT ht).2.1 (sub_pos.mpr V.Ω1)
  have h₁ := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (sub_lt_sub_right V.kY 1) (sub_pos.mpr V.Ω1)) V.z_pos
  have h₂ := mul_pos V.z_pos (sub_pos.mpr V.nY)
  have e : (V.M 1 - 1) * ((V.n - 1) * V.Ω) =
      (V.Y - 1) * (V.n - 1) * V.Ω + V.N * (-V.J 1) * (V.n - 1) := by
    rw [M,div_one]
    have h₀ := V.ep
    have ho := V.Op
    field_simp
    ring
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (mul_pos V.z_pos V.Ωp),e]
  linarith only [he,h₁,h₂,V.unit_charge H]


end SPR.N9.FreeRate.View
end
