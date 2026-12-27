import SPR.N9.Room115.Joint

/-!
# Keep the true quartic discrepancy in the third divided difference
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open SPR.N8 Polynomial
variable (D : Axis)

/-- Read both leading coefficients without expanding the true quartics. -/
theorem top_eq : D.g-D.p = D.E.coeff 4 := by
  have h₀ := D.account_all 0
  have h₁ := D.account_all 1
  have h₂ := D.account_all (-1)
  unfold allowance surplus at h₀ h₁ h₂
  linear_combination h₁ / 2 + h₂ / 2 - h₀

theorem third_eq :
    D.p*(D.n-D.δ)-D.g*D.opening =
      D.E.coeff 3 + (D.α+D.i+D.k+D.δ)*D.E.coeff 4 := by
  have h₀ := D.account_all 0
  have h₁ := D.account_all 1
  unfold allowance surplus at h₀ h₁
  unfold opening
  linear_combination h₁-h₀ + (D.k+D.δ-1)*D.top_eq

theorem late {x : ℝ} (hx : 0 ≤ x) :
    D.g*((D.δ-x)+D.opening) ≤ D.p*(D.n-x) := by
  have he : D.p*(D.n-x) - D.g*((D.δ-x)+D.opening) =
      D.E.coeff 3 + (D.α+D.i+D.k+x)*D.E.coeff 4 := by
    linear_combination D.third_eq + (x-D.δ)*D.top_eq
  rw [← sub_nonneg,he]
  have ha := D.ap
  have hi := D.ap.trans D.ai
  have hk := hi.trans D.ik
  have hc := D.width.coeff 3
  have hu := D.width.coeff 4
  positivity

end
end SPR.N9.Width115.Axis
