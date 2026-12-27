import SPR.N9.FreeCross.Balance

/-!
# Use a single normalization for the four readings of the same rational function
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open SPR.N8.Intersection
variable {V : View}

/-- The scaled model uses the actual pair of positive masses and the same
leading ratio at v, x, y, p and q. -/
theorem Choice.transfer (H : V.Choice) (L : V.Low) : H.model.Conclusion := by
  let c := 1 / V.ceiling
  have hc : 1 < c := (one_lt_div V.ceiling_pos).mpr V.ceiling_lt
  have hp := one_pos.trans hc
  have h₁ := V.v1.trans V.oneH
  have h₂ := V.v1.trans V.oneL
  have h₃ : c * V.M V.v ≤ 1 := by
    rw [show c = 1 / V.ceiling by rfl,div_mul_eq_mul_div,one_mul,div_le_iff₀ V.ceiling_pos,one_mul]
    exact (V.m_upper L).le
  have h₄ : 1 + V.m * H.X ≤ c * V.M 1 := by
    rw [show c = 1 / V.ceiling by rfl,div_mul_eq_mul_div,one_mul,
      le_div_iff₀ V.ceiling_pos,mul_comm _ V.ceiling]
    exact H.price.trans (V.m_lower L H.tp H.cap).le
  apply H.model.transfer (d := V.n - V.h) (sub_pos.mpr V.hn) (sub_lt_sub_left V.oneH _)
    (mul_pos hp V.firstPos) (mul_pos hp V.lastPos)
  · exact (mass_value V.vp h₁.ne' h₂ c).trans_le h₃
  · change 1 + (V.n - V.v - (V.n - 1)) * H.X ≤ _
    rw [sub_sub_sub_cancel_left]
    exact h₄.trans_eq (mass_value (V := V) one_pos V.oneH.ne' V.oneL c).symm
  · have h := V.inv_bound.trans (V.center_lower L)
    exact (h.trans (lt_mul_of_one_lt_left (V.inv_pos.trans h) hc)).trans_eq
      (H.intercept c).symm
  · have h := V.center_cost L H.tp H.cap
    exact (h.trans (lt_mul_of_one_lt_left ((V.fee_pos H.tp).trans h) hc)).trans_eq
      (H.cost c).symm


end SPR.N9.FreeRate.View
end
