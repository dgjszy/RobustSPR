import SPR.N9.Hermite66.Read

/-!
# Recovering both jets from the polynomial double zeros
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

def gap (W R : ℝ[X]) (l : ℝ) :=
  X * (X-C L.u)^2 * (X-C L.v)^2 * R - (X-C L.h)*(C l-X)*W

private theorem clear {T U V x z W W' R R' : ℝ}
    (h : T*U^2*V^2*R-x*z*W = 0)
    (h' : (U^2*V^2+2*T*U*V^2+2*T*U^2*V)*R+T*U^2*V^2*R' -
      ((z-x)*W+x*z*W') = 0) :
    let J := V*U*T
    let I := V^2*U^3*T^2
    let X := x*W*J
    let F := W*J + x*(W'*J-W*(3*U*T+2*V*T+V*U))
    I*V^2*R = V*z*X ∧ I*V^2*R' = (z-V)*X + V*z*F := by
  dsimp only
  constructor
  · linear_combination (V^2*U*T)*h
  · linear_combination (V^2*U*T)*h' - V*(U*V+2*T*V+2*T*U)*h

theorem read {W R : ℝ[X]} {l x : ℝ}
    (h : (L.gap W R l).eval (L.h+x) = 0)
    (hd : (L.gap W R l).derivative.eval (L.h+x) = 0) :
    let V := L.H+x
    let z := l-(L.h+x)
    let I := L.denom x
    let X := L.val W x
    I*V^2*R.eval (L.h+x) = V*z*X ∧
      I*V^2*R.derivative.eval (L.h+x) = (z-V)*X + V*z*L.slope W x := by
  simp only [gap,derivative_mul,derivative_pow,derivative_sub,derivative_C,derivative_X,
    sub_zero,mul_one,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_C,eval_one,eval_zero,
    show L.h+x-L.u = L.U+x by unfold U; ring,
    show L.h+x-L.v = L.H+x by unfold H; ring,add_sub_cancel_left] at h hd
  apply clear (W' := W.derivative.eval (L.h+x)) h
  linear_combination hd

end Window

end
end SPR.N9.Hermite66
