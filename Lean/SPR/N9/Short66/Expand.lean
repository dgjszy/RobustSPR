import SPR.N9.Short66.Terms

/-!
# Factor the homogeneous comparison one subexpression at a time
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

variable (s : Zone) (l y D Y p v a b u n : ℝ)

theorem forLoss (hy : Y = y*D) :
    Y^2*(10*D^2-(loss s:ℝ)*Y^2*l^2) = 10*D^4*discount s l y := by
  rw [hy,discount]
  ring

theorem forFront (ha : D-Y*p = a*(D*b)) :
    (D*b)^2*u^2+4*(D-Y*p)*(D*b)*u*p = 4*(D*b)^2*front a p u := by
  rw [ha,front]
  ring

theorem forTail (ha : D-Y*p = a*(D*b)) (hv : 0 ≤ v) :
    (D*b+v*(D-Y*p))^2*(2+v*n)^4 =
      4*(4*(1+v)^4)*(D*b)^2*(tail a n v)^2 := by
  rw [ha,tail]
  have h : 0 < 1+v := by positivity
  field_simp
  ring

theorem forFee (ha : D-Y*p = a*(D*b)) :
    (D-Y*p)^2*p*l = (D*b)^2*(a^2*p*l) := by
  rw [ha]
  ring

set_option maxHeartbeats 700000 in
-- Linearity in the two endpoint weights and the multiplier.
theorem balance (t : Bool) (P J c L K A Z M : ℝ) :
    let C := c*J
    let W := 4*P*(D*b)^2*Z
    let F := 4*(D*b)^2*K
    let U := 40*P*b^2
    let B := (D*b)^2*A
    let V := if t then W-P*F else 0
    let g := J*(4*(10*D^4*L)*P*b^2-10*P*D^2*(F+4*B)) -
      10*v*D^2*C*(4*P*B+V)
    let w := if t then v*c else 0
    9000*g-M*C*D^4*U =
      J*D^4*U*(9000*(L-((1-w)*K+A*(1+v*c)+w*Z))-M*c) := by
  cases t <;> simp only [Bool.false_eq_true,if_true,if_false] <;> ring

end
end SPR.N9.Short66
