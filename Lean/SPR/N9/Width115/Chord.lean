import SPR.N9.Width115.Axis

/-!
# One second divided difference, with the leading discrepancy retained
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open Polynomial SPR.N8
variable (D : Axis)

def allowance (t : ℝ) :=
  D.E.coeff 2 + D.E.coeff 3*(D.α+D.i+t) +
    D.E.coeff 4*(D.α^2+D.α*D.i+D.i^2+(D.α+D.i)*t+t^2)

def surplus (t : ℝ) :=
  D.g*((D.γ-t-D.gap)*(D.δ-t)-D.rest) - D.p*((D.k-t)*(D.n-t))

def chord (t : ℝ) :=
  (D.i-D.α)*D.E.eval t - (D.i-t)*D.E.eval D.α - (t-D.α)*D.E.eval D.i

theorem via_coefficients (t : ℝ) :
    D.chord t = (D.i-D.α)*(t-D.α)*(t-D.i)*D.allowance t := by
  unfold chord allowance
  simp only [eval_eq_sum_range' (show D.E.natDegree < 5 from Nat.lt_succ_of_le D.width.degree),
    Finset.sum_range_succ,Finset.sum_range_zero]
  ring

theorem via_roots (t : ℝ) :
    D.chord t = (D.i-D.α)*(t-D.α)*(t-D.i)*D.surplus t := by
  rw [chord,D.actual,D.actual,D.actual]
  unfold surplus rest prod gap
  ring

theorem allowance_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.allowance t := by
  have h := D.ap
  have hi := D.ap.trans D.ai
  have h₂ := D.width.coeff 2
  have h₃ := D.width.coeff 3
  have h₄ := D.width.coeff 4
  unfold allowance
  positivity

theorem account {t : ℝ} (ha : t ≠ D.α) (hi : t ≠ D.i) :
    D.surplus t = D.allowance t :=
  mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_pos.mpr D.ai).ne' (sub_ne_zero.mpr ha))
    (sub_ne_zero.mpr hi)) ((D.via_roots t).symm.trans (D.via_coefficients t))

end
end SPR.N9.Width115.Axis
