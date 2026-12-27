import SPR.N9.Laurent.Frame

/-!
# Mean exponents for quartic widths, including constant widths
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

open Tail56 (mean)
open Tail56.Price (coeff exponent values)

variable {D : ℝ[X]} (w : Width D)
include w

theorem range {t : ℝ} (ht : 0 < t) : 0 ≤ mean D t ∧ mean D t ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := values w.degree t
  have hp := w.pos t ht
  rw [mean,div_le_iff₀ hp]
  constructor
  · apply div_nonneg _ hp.le
    rw [← h₂]
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (w.coeff _) (pow_pos ht _).le) (by positivity)
  rw [← h₁,← h₂,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (w.coeff _) (pow_pos ht _).le)
  fin_cases i <;> norm_num [exponent]

theorem monotone {u v : ℝ} (hu : 0 < u) (hv : u < v) : mean D u ≤ mean D v := by
  have hp := hu.trans hv
  rw [mean,mean,div_le_div_iff₀ (w.pos _ hu) (w.pos _ hp)]
  have hd := w.degree
  have hh := D.natDegree_derivative_le
  simp only [eval_eq_sum_range' (show D.natDegree < 5 by omega),
    eval_eq_sum_range' (show D.derivative.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have h (i j k : ℕ) : 0 ≤ D.coeff i * D.coeff j * (u * v)^i * (v^k - u^k) :=
    mul_nonneg (mul_nonneg (mul_nonneg (w.coeff i) (w.coeff j))
      (pow_nonneg (mul_pos hu hp).le i)) (sub_nonneg.mpr (pow_le_pow_left₀ hu.le hv.le _))
  linarith only [h 0 1 1,h 0 2 2,h 0 3 3,h 0 4 4,h 1 2 1,h 1 3 2,
    h 1 4 3,h 2 3 1,h 2 4 2,h 3 4 1]

end
end SPR.N9.Laurent

