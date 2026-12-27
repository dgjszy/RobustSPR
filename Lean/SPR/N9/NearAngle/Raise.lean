import SPR.N9.NearAngle.Physical

/-!
# Pay for raising γ to n using a slope no larger than one
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def bend (t : ℝ) := t * (t - V.i) / (t + (V.δ - V.i))

theorem i_lt_one : V.i < 1 := V.iA.trans V.A1
theorem i_lt_γ : V.i < V.γ := V.iA.trans V.Aγ
theorem i_lt_n : V.i < V.n := V.i_lt_γ.trans V.γn
theorem i_lt_δ : V.i < V.δ := V.i_lt_one.trans V.δ1

theorem first_bend :
    V.β * V.bend V.γ ≤ (V.γ - V.Y - V.β) * (V.δ - V.Y) := by
  have hg := V.γp
  have hi := sub_pos.mpr V.i_lt_γ
  have hd := sub_pos.mpr V.i_lt_δ
  have ha := sub_pos.mpr (V.α0.trans hg)
  have hr : V.bend V.γ ≤ (V.γ - V.α) * (V.γ - V.i) / (V.γ - V.α + (V.δ - V.i)) := by
    rw [bend,div_le_div_iff₀ (add_pos hg hd) (add_pos ha hd)]
    linarith only [mul_pos (neg_pos.mpr V.α0) (mul_pos hi hd)]
  apply (mul_le_mul_of_nonneg_left hr V.beta_pos.le).trans
  rw [← mul_div_assoc,div_le_iff₀ (add_pos ha hd)]
  exact V.gap_budget

theorem bend_rise : V.bend V.n - V.bend V.γ ≤ V.n - V.γ := by
  have hh := sub_pos.mpr V.i_lt_δ
  have hn := add_pos V.n_pos hh
  have hg := add_pos V.γp hh
  unfold bend
  field_simp
  linarith only [mul_pos (one_pos.trans V.δ1) (mul_pos hh (sub_pos.mpr V.γn))]

theorem budget_raised :
    V.β * (V.width * (V.n + (V.δ - V.i)) + V.n * (V.n - V.i)) ≤
      V.z * V.width * (V.n + (V.δ - V.i)) := by
  have hc : V.β ≤ V.width := by
    unfold width
    linarith only [V.open_pos,V.nY,V.γδ]
  have h₁ := mul_le_mul_of_nonneg_left V.bend_rise V.beta_pos.le
  have h₂ := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr V.γn.le)
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub_left V.nY.le V.δ) V.open_pos.le
  have h₄ : V.β * V.bend V.n ≤ (V.z - V.β) * V.width := by
    have h₅ := mul_pos V.width_pos (sub_pos.mpr V.nY)
    have ht := V.first_bend
    simp only [width,z] at h₂ h₅ ⊢
    linarith only [ht,h₁,h₂,h₃,h₅]
  rw [bend,← mul_div_assoc,div_le_iff₀ (add_pos V.n_pos (sub_pos.mpr V.i_lt_δ))] at h₄
  linarith only [h₄]

theorem product_raised :
    V.T₀*(V.n + (V.δ - V.i)) ≤ V.β * (V.n - V.i) * (V.δ - V.i) := by
  have hd := sub_pos.mpr V.i_lt_δ
  have ha := sub_pos.mpr (V.α0.trans V.γp)
  have h₁ : V.T₀ ≤ V.β * (V.δ - V.i) := by
    apply le_of_mul_le_mul_right _ (add_pos ha hd)
    refine V.product_budget.trans ?_
    have h₂ : V.γ - V.i ≤ V.γ - V.α + (V.δ - V.i) := by linarith only [V.α0,V.δ1]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left h₂ (mul_pos V.beta_pos hd).le
  linarith only [V.product_budget,mul_pos V.T_pos (neg_pos.mpr V.α0),
    mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr V.γn.le)]

end SPR.N9.FreeRate.View
end
