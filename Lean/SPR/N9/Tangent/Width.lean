import SPR.N9.Tangent.Reading
import SPR.N9.Tangent.Gain

/-!
# The same width pays at least its tangent

Use the ordinary coefficients, also when the support has gaps.
No degree bound is needed here.
-/

namespace SPR.N9.Tangent

open Polynomial

variable {x y a v s : ℝ} {p : ℝ[X]}

private theorem power (hx : 0 < x) (hy : x < y) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (C a * X ^ n).derivative.eval x ∧
    (C a * X ^ n).eval x + (y - x) * (C a * X ^ n).derivative.eval x ≤
      (C a * X ^ n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : 0 ≤ (C a * X ^ n).eval x := by
      rw [eval_mul,eval_C,eval_pow,eval_X]
      positivity
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,eval_add]
    simp only [eval_mul,eval_X] at hm ih ⊢
    refine ⟨add_nonneg (mul_nonneg ih.1 hx.le) hm, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right ih.2 (hx.trans hy).le,
      mul_nonneg (sq_nonneg (y - x)) ih.1]

private theorem coeffs (hc : ∀ i, 0 ≤ p.coeff i) (hx : 0 < x) (hy : x < y) :
    0 ≤ p.derivative.eval x ∧ p.eval x + (y - x) * p.derivative.eval x ≤ p.eval y := by
  have h := p.as_sum_range_C_mul_X_pow' (n := p.natDegree + 1) (Nat.lt_succ_self _)
  generalize hq : p.natDegree + 1 = n at h
  suffices ∀ q : ℝ[X], q = ∑ i ∈ Finset.range n, C (p.coeff i) * X ^ i →
      0 ≤ q.derivative.eval x ∧ q.eval x + (y - x) * q.derivative.eval x ≤ q.eval y from
    this p h
  rintro _ rfl
  rw [map_sum,eval_finsetSum,eval_finsetSum,eval_finsetSum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_nonneg fun i _ ↦ (power hx hy (hc i) i).1,
    Finset.sum_le_sum fun i _ ↦ (power hx hy (hc i) i).2⟩

theorem width (hc : ∀ i, 0 ≤ p.coeff i) (hx : 0 < x) (hy : x < y)
    (hp : 0 < p.eval x) : ∃ v s, Reading x y p v s ∧ Gain v 1 s := by
  obtain ⟨h₁,h₂⟩ := coeffs hc hx hy
  refine ⟨p.eval y / p.eval x, (y - x) * p.derivative.eval x / p.eval x,
    ⟨hp.ne', (div_mul_cancel₀ _ hp.ne').symm, (div_mul_cancel₀ _ hp.ne').symm⟩,
    one_pos, div_nonneg (mul_nonneg (sub_nonneg.mpr hy.le) h₁) hp.le, ?_⟩
  rw [mul_one,le_div_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  exact h₂

end SPR.N9.Tangent
