import SPR.N8.Middle.Width

/-!
# Both monotone power comparisons at the reflected even endpoint
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open Middle

variable {P : ℝ[X]} (hp : Width P) {x y : ℝ}

include hp

/-- A vanishing coefficient at zero permits division by one power of t. -/
theorem firstPower (h₀ : P.coeff 0 = 0) (hx : 0 < x) (hxy : x < y) :
    P.eval x * y ≤ P.eval y * x := by
  rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m _
  cases m with
  | zero => simp [h₀]
  | succ j =>
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le j)
      (mul_nonneg (hp.coeff (j+1)) (mul_pos hx (hx.trans hxy)).le)
    simp only [pow_succ]
    linarith only [hs]

/-- Degree four is essential because the original constant term can vary. -/
theorem fourthPower (hx : 0 < x) (hxy : x < y) :
    P.eval y * x ^ 4 ≤ P.eval x * y ^ 4 := by
  rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hn : j ≤ 4 := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hp.degree
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le (4-j))
    (mul_nonneg (hp.coeff j) (mul_nonneg (pow_nonneg hx.le j)
      (pow_nonneg (hx.trans hxy).le j)))
  rw [← Nat.add_sub_of_le hn, pow_add, pow_add]
  linarith only [hs]

end
end SPR.N8.Reverse567
