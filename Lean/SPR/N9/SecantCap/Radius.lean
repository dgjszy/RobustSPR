import Mathlib.Tactic

/-!
# Two tests on a single high-root ratio

Write J for (K − z)/(h − e). The two products are increasing
past J = 1/2 after clearing the same linear denominator.
-/

noncomputable section
namespace SPR.N9.SecantCap

/-- Lower bound for the price after charging 1/50 for the two low shares. -/
def rate (J : ℝ) := 833 / 600 * ((1 + J) / (1 + 2 * J))

def demand (J : ℝ) := J * rate J * (49 / 50 * rate J - 3 / 49)

variable {J : ℝ}

theorem positive (hj : 0 < J) : 0 < rate J := by
  unfold rate
  positivity

theorem half (hj : 0 < J) (hr : rate J < 51 / 49) : 1 / 2 < J := by
  unfold rate at hr
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at hr
  linarith

theorem first_cost (hj : 1 / 2 < J) : 1 < demand J * (1 + rate J) := by
  let u := 2 * J - 1
  have hu : 0 < u := by unfold u; linarith
  rw [show J = (u + 1) / 2 by unfold u; ring]
  unfold demand rate
  have hd : 0 < 1 + 2 * ((u + 1) / 2) := by positivity
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem second_cost (hj : 1 / 2 < J) : 1 - J * rate J < demand J := by
  let u := 2 * J - 1
  have hu : 0 < u := by unfold u; linarith
  rw [show J = (u + 1) / 2 by unfold u; ring]
  unfold demand rate
  have hd : 0 < 1 + 2 * ((u + 1) / 2) := by positivity
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

end SPR.N9.SecantCap
end
