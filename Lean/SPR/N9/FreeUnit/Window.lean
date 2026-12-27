import SPR.N9.FreeUnit.Budget

/-!
# Use of a single window at all three comparisons
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem first_pair : V.η / V.ρ* (V.π / V.c) < V.window := by
  rw [η,ρ,π,c,loc,loc,loc,loc,div_div_div_cancel_right₀ V.pos.ne',
    div_div_div_cancel_right₀ V.pos.ne']
  have hp := sub_pos.mpr (V.src.zξ.trans V.src.ξπ)
  have h₁ := div_lt_div_of_pos_left (sub_pos.mpr V.src.zη)
    (sub_pos.mpr V.src.za) (sub_lt_sub_right V.src.aρ V.src.z)
  have h₂ := div_lt_div_of_pos_left hp
    (sub_pos.mpr V.src.zb) (sub_lt_sub_right V.src.bc V.src.z)
  exact mul_lt_mul h₁ h₂.le (div_pos hp (sub_pos.mpr V.src.zc))
    (div_pos (sub_pos.mpr V.src.zη) (sub_pos.mpr V.src.za)).le

theorem η_window : V.η / V.ρ < V.window :=
  (lt_mul_of_one_lt_right (div_pos V.ηp V.ρp)
    ((one_lt_div V.cp).mpr V.cπ)).trans V.first_pair

theorem π_window : V.π / V.c < V.window :=
  (lt_mul_of_one_lt_left (div_pos (V.cp.trans V.cπ) V.cp)
    ((one_lt_div V.ρp).mpr V.ρη)).trans V.first_pair

theorem c_total : V.π * V.total < V.c := by
  have h := (mul_lt_mul_of_pos_right V.π_window V.total_pos).trans
    (V.window_lt.trans V.unpaid_lt)
  rwa [div_mul_eq_mul_div,div_lt_one V.cp] at h

theorem c_mass : V.π * V.μ < V.c := by
  have h := (mul_lt_mul_of_pos_right V.π_window V.μp).trans
    ((mul_comm V.window V.μ).trans_lt V.window_mass)
  rwa [div_mul_eq_mul_div,div_lt_one V.cp] at h

theorem eta_total : (V.η + V.u) * V.total < V.ρ := by
  have h := (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left V.η_window (add_pos V.ηp V.up)) V.total_pos).trans V.shifted
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ V.ρp] at h
  apply lt_of_mul_lt_mul_left _ V.ηp.le
  linarith only [h]

theorem shift_debit : V.u < (1 - V.debit) * (V.η + V.u) := by
  have h : V.u / (V.η + V.u) < V.src.shiftLoss := by
    rw [u,η,loc,← add_div,div_div_div_cancel_right₀ V.pos.ne']
    exact V.src.shift_paid
  rw [← div_lt_iff₀ (add_pos V.ηp V.up)]
  exact h.trans (by have he := V.debit_lt; unfold unpaid at he; linarith only [he])

theorem risk_lt : V.risk < V.total := by
  unfold total
  linarith only [V.cost_pos,le_mul_of_one_le_left V.risk_pos.le V.price_ge]


end SPR.N9.FreeUnit.Chart
end
