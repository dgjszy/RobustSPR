import SPR.N9.FreeRows.Transfer

/-!
# The same angular and odd multipliers at y in both costs
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem mark_y (H : V.Low) :
    V.N * V.odd V.y * (V.y - V.A) * (V.δ - V.y) / (V.y - V.k) ≤ V.N * V.J V.y := by
  have h₀ := H.bound (by simp : V.y ∈ [V.v,1,V.y,V.p]) V.y_pos
  have ha := V.A1.trans V.oneY
  have h₁ := V.angle_large ha
  have h₂ := sub_pos.mpr V.ny
  have h₃ := sub_pos.mpr V.ky
  have h₄ := sub_pos.mpr V.yδ
  have h₅ := sub_pos.mpr ha
  have h₆ := V.pay_pos
  have hw : V.y - V.n ≤ V.χ V.y * V.angle V.y * (V.y - V.γ) :=
    (sub_le_sub_left V.γn.le _).trans (le_mul_of_one_le_left
      (sub_nonneg.mpr (V.γn.trans V.ny).le) (one_lt_mul_of_le_of_lt h₀ h₁).le)
  rw [div_le_iff₀ h₃]
  apply le_of_mul_le_mul_right _ h₂
  refine le_trans (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ V.N * V.odd V.y * (V.y - V.A) * (V.δ - V.y) by positivity)) ?_
  exact le_of_eq (by linear_combination -V.N * V.row_y)

theorem price_y (H : V.Low) :
    (V.δ - V.n) * (V.N * V.odd V.y * (V.y - V.A) / (V.y * (V.n - V.k))) / V.Ω <
      V.center - V.M V.n := by
  have hc := (div_lt_div_of_pos_left V.Yp V.γp (V.γn.trans V.ny)).trans
    (V.center_lower H)
  refine lt_trans ?_ V.step_bound
  have ha := V.Ωp
  have hy := V.y_pos
  have hk := sub_pos.mpr V.kn
  have hh := sub_pos.mpr V.ky
  have hd := sub_pos.mpr V.yδ
  have he := V.ep
  have ho := V.Op
  have h₀ : V.N * V.odd V.y * (V.y - V.A) * (V.δ - V.y) / (V.y - V.k) / (V.Ω * V.y) <
      V.center - V.M V.y := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (V.mark_y H) (mul_pos ha hy).le) ?_
    have h : V.N * V.J V.y / (V.Ω * V.y) = V.Y / V.y - V.M V.y := by
      unfold M
      field_simp
      ring
    rw [h]
    exact sub_lt_sub_right hc _
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left h₀ V.stepPos)
  unfold step
  field_simp

/-- Fourth bound of (519) on the original seven - root chart. -/
theorem center_cost (H : V.Low) {T : ℝ} (hT : 0 ≤ T) (ht : T ≤ max V.τ V.m) :
    (V.δ - V.n) * (V.high T / V.n) / V.Ω < V.center - V.M V.n :=
  (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (V.high_y hT ht)
    (sub_pos.mpr V.nδ)) V.Ωp).trans (V.price_y H)


end SPR.N9.FreeRate.View
end
