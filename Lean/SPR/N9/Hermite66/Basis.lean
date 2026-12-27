import SPR.N9.Hermite66.Read

/-!
# Recovering the two derivatives without logarithmic division
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

theorem basis_eval (i j k : ℕ) (x : ℝ) :
    (L.basis i j k).eval (L.h+x) =
      (L.h+x)^i*(L.U+x)^(1-j)*(L.H+x)^(1-k) := by
  simp only [basis,eval_mul,eval_pow,eval_X,eval_sub,eval_C]
  rw [show L.h+x-L.u = L.U+x by unfold U; ring,
    show L.h+x-L.v = L.H+x by unfold H; ring]

private theorem power (y : ℝ) (n : ℕ) : ((n : ℝ)*y^(n-1))*y = n*y^n := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,pow_succ,mul_assoc]

set_option maxHeartbeats 800000 in
theorem basis_deriv (i j k : ℕ) (hj : j ≤ 1) (hk : k ≤ 1) (x : ℝ) :
    let V := L.H+x
    let U := L.U+x
    let T := L.h+x
    (derivative (L.basis i j k)).eval T * (V*U*T) =
      (L.basis i j k).eval T *
        (i*V*U + (1-(j:ℝ))*V*T + (1-(k:ℝ))*U*T) := by
  dsimp only
  rw [L.basis_eval]
  simp only [basis,derivative_mul,derivative_pow,derivative_sub,derivative_X,
    derivative_C,sub_zero,mul_one,eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C]
  rw [show L.h+x-L.u = L.U+x by unfold U; ring,
    show L.h+x-L.v = L.H+x by unfold H; ring]
  have h₁ := power (L.h+x) i
  have h₂ := power (L.U+x) (1-j)
  have h₃ := power (L.H+x) (1-k)
  rw [Nat.cast_sub hj,Nat.cast_one] at h₂
  rw [Nat.cast_sub hk,Nat.cast_one] at h₃
  simp only [Nat.cast_sub hj,Nat.cast_sub hk,Nat.cast_one]
  linear_combination
    (L.U+x)^(1-j)*(L.H+x)^(1-k)*(L.H+x)*(L.U+x)*h₁ +
    (L.h+x)^i*(L.H+x)^(1-k)*(L.H+x)*(L.h+x)*h₂ +
    (L.h+x)^i*(L.U+x)^(1-j)*(L.U+x)*(L.h+x)*h₃

end Window

end
end SPR.N9.Hermite66
