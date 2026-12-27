import SPR.N9.Ratio.Residual

/-!
# Two readings and a first derivative

Record the normalized value at the second point and the normalized
initial slope. A double contact identifies both pieces of information.
-/

namespace SPR.N9.Tangent

open Polynomial Ratio

/-- The second reading and the first slope, in units of the initial value. -/
structure Reading (x y : ℝ) (p : ℝ[X]) (v s : ℝ) : Prop where
  ne : p.eval x ≠ 0
  sec : p.eval y = v * p.eval x
  tan : (y - x) * p.derivative.eval x = s * p.eval x

variable {x y z v s w t : ℝ} {p q : ℝ[X]} {m : ℕ}

namespace Reading

theorem mul (a : Reading x y p v s) (b : Reading x y q w t) :
    Reading x y (p * q) (v * w) (s + t) := by
  refine ⟨by rw [eval_mul]; exact mul_ne_zero a.ne b.ne, ?_, ?_⟩
  · rw [eval_mul,eval_mul,a.sec,b.sec]
    ring
  rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_mul]
  linear_combination q.eval x * a.tan + p.eval x * b.tan

theorem sq (a : Reading x y p v s) : Reading x y (p ^ 2) (v ^ 2) (2 * s) := by
  rw [pow_two,pow_two,two_mul]
  exact a.mul a

theorem neg (a : Reading x y p v s) : Reading x y (-p) v s := by
  refine ⟨by simpa using a.ne, ?_, ?_⟩
  · rw [eval_neg,a.sec,eval_neg,mul_neg]
  rw [map_neg,eval_neg,eval_neg,mul_neg,mul_neg,a.tan]

theorem agree (a : Reading x y p v s) (b : Reading x y q w t)
    (hs : Sheet (p - q) m) (hx : 0 < x)
    (h₁ : (p - q).eval x = 0) (h₂ : (p - q).eval y = 0) :
    v = w ∧ s = t := by
  have ht : (p - q).derivative.eval x = 0 := by
    obtain ⟨f,hf⟩ := square_dvd hs hx h₁
    rw [hf]
    simp [derivative_mul,pow_two]
  rw [map_sub,eval_sub,sub_eq_zero] at ht
  rw [eval_sub,sub_eq_zero] at h₁ h₂
  constructor
  · apply mul_right_cancel₀ a.ne
    rw [← a.sec,h₂,b.sec,h₁]
  apply mul_right_cancel₀ a.ne
  rw [← a.tan,ht,b.tan,h₁]

theorem linear (h : x ≠ z) :
    Reading x y (X - C z) (1 - (y - x) / (z - x)) (-((y - x) / (z - x))) := by
  have hh := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨by simpa using sub_ne_zero.mpr h, ?_, ?_⟩
  · simp only [eval_sub,eval_X,eval_C]
    field_simp
    ring
  simp only [map_sub,derivative_X,derivative_C,sub_zero,eval_one,eval_sub,eval_X,eval_C]
  field_simp
  ring

theorem constant (h : p.eval x ≠ 0) (hd : p.natDegree ≤ 0) : Reading x y p 1 0 := by
  refine ⟨h,?_,?_⟩
  · rw [eq_C_of_natDegree_le_zero hd,eval_C,eval_C,one_mul]
  rw [eq_C_of_natDegree_le_zero hd,derivative_C,eval_zero,mul_zero,zero_mul]

theorem affine (h : p.eval x ≠ 0) (hd : p.natDegree ≤ 1) (y : ℝ) :
    ∃ s, Reading x y p (1 + s) s := by
  have hp : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    convert p.as_sum_range_C_mul_X_pow' (n := 2) (Nat.lt_succ_of_le hd) using 1
    simp [Finset.sum_range_succ]
  refine ⟨(y - x) * p.derivative.eval x / p.eval x,h,?_,?_⟩
  · rw [add_mul,div_mul_cancel₀ _ h,hp]
    simp [derivative_mul]
    ring
  rw [div_mul_cancel₀ _ h]

end Reading
end SPR.N9.Tangent
