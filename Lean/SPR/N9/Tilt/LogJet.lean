import SPR.N9.Ratio.Residual

/-!
# A logarithmic derivative at any positive contact
-/

namespace SPR.N9.Tilt

open Polynomial

noncomputable section



variable {p q : ℝ[X]} {a b x u v : ℝ}

structure Jet (p : ℝ[X]) (x r : ℝ) : Prop where
  ne : p.eval x ≠ 0
  value : p.derivative.eval x = r * p.eval x

namespace Jet

theorem self (h : p.eval x ≠ 0) : Jet p x (p.derivative.eval x / p.eval x) :=
  ⟨h,(div_mul_cancel₀ _ h).symm⟩

theorem at_X (hx : 0 < x) : Jet X x (1 / x) := by
  simpa only [derivative_X,eval_one,eval_X] using self
    (show (X : ℝ[X]).eval x ≠ 0 by simpa using hx.ne')

theorem line (h : x ≠ a) : Jet (X-C a) x (1/(x-a)) := by
  simpa only [map_sub,derivative_X,derivative_C,sub_zero,eval_one,eval_sub,eval_X,eval_C] using
    self (show (X - C a : ℝ[X]).eval x ≠ 0 by simpa using sub_ne_zero.mpr h)

theorem const (x : ℝ) (h : a ≠ 0) : Jet (C a) x 0 :=
  ⟨by simpa using h,by simp⟩

theorem mul (h : Jet p x u) (k : Jet q x v) : Jet (p*q) x (u+v) := by
  refine ⟨by rw [eval_mul]; exact mul_ne_zero h.ne k.ne,?_⟩
  rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,h.value,k.value]
  ring

theorem square (h : Jet p x u) : Jet (p^2) x (2*u) := by
  rw [sq,two_mul]
  exact h.mul h

theorem contact {m : ℕ} (h : Jet p x u) (k : Jet q x v) (hs : Ratio.Sheet (p - q) m)
    (hx : 0 < x) (he : (p - q).eval x = 0) : u = v := by
  obtain ⟨r,hr⟩ := Ratio.square_dvd hs hx he
  have h₁ : (p - q).derivative.eval x = 0 := by rw [hr]; simp [derivative_mul,pow_two]
  rw [map_sub,eval_sub,h.value,k.value,sub_eq_zero] at h₁
  rw [eval_sub,sub_eq_zero] at he
  rw [← he] at h₁
  exact mul_right_cancel₀ h.ne h₁

theorem limit (he : ∀ k, 0 ≤ p.coeff k) (hd : p.natDegree ≤ 4)
    (hx : 0 < x) (hp : 0 < p.eval x) :
    0 ≤ p.derivative.eval x / p.eval x ∧ p.derivative.eval x / p.eval x ≤ 4 / x := by
  have ha := he 0
  have hb := he 1
  have hc := he 2
  have hd' := he 3
  have he' := he 4
  have h : p = C (p.coeff 0) + C (p.coeff 1)*X + C (p.coeff 2)*X^2 +
      C (p.coeff 3)*X^3 + C (p.coeff 4)*X^4 := by
    convert p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd) using 1
    simp [Finset.sum_range_succ]
  have h₁ : p.derivative.eval x = p.coeff 1 + 2*p.coeff 2*x + 3*p.coeff 3*x^2 +
      4*p.coeff 4*x^3 := by
    conv => lhs; rw [h]
    simp [derivative_mul,derivative_pow]
    ring
  rw [h₁]
  refine ⟨div_nonneg (by positivity) hp.le,?_⟩
  rw [div_le_div_iff₀ hp hx]
  conv => rhs; rw [h]
  simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X]
  linarith only [ha,mul_nonneg hb hx.le,mul_nonneg hc (sq_nonneg x),
    mul_nonneg hd' (pow_pos hx 3).le]

end Jet

end
end SPR.N9.Tilt

