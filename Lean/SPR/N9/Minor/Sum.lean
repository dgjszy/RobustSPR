import SPR.N9.Minor.Ledger

/-!
# Symmetrizing five terms in each factor
-/

namespace SPR.N9.Minor

noncomputable section

open Finset

variable {a : ℕ → ℝ} {P Q : ℕ → ℕ → ℝ}

theorem quad_comm (a : ℕ → ℝ) (P : ℕ → ℕ → ℝ) :
    quad a (fun i j ↦ P j i) = quad a P := by
  unfold quad
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ ↦ by rw [mul_comm (a j)]

theorem quad_add (P Q : ℕ → ℕ → ℝ) :
    quad a (fun i j ↦ P i j + Q i j) = quad a P + quad a Q := by
  simp only [quad,mul_add,sum_add_distrib]

theorem quad_scale (P : ℕ → ℕ → ℝ) (r : ℝ) :
    quad a (fun i j ↦ r * P i j) = r * quad a P := by
  unfold quad
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

theorem quad_compare {r : ℝ}
    (ha : ∀ i < 5, 0 ≤ a i) (hp : ∀ i j, P i j = P j i)
    (h : ∀ i < 5, ∀ j < 5, i ≤ j → Q i j + Q j i ≤ r * P i j * 2) :
    quad a Q ≤ r * quad a P := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  conv => lhs; rw [two_mul]; rhs; rw [← quad_comm]
  rw [← quad_add,← quad_scale,← quad_scale]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha i hi') (ha j hj'))
  dsimp only
  rw [mul_comm 2]
  rcases le_total i j with h₁ | h₁
  · exact h i hi' j hj' h₁
  · rw [hp,add_comm]
    exact h j hj' i hi' h₁
end
end SPR.N9.Minor

