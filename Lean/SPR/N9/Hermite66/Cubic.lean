import SPR.N9.Hermite66.Read

/-!
# Exact cubic extrapolation without intermediate nodes
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

/-- Hermite extrapolation multiplied by the cube of the node distance. -/
theorem cubic {R : ℝ[X]} (hr : R.natDegree ≤ 3) :
    let A := L.H+L.a
    let B := L.H+L.c
    L.b^3 * R.eval L.v =
      (L.b-2*A)*B^2*R.eval L.m - L.b*A*B^2*R.derivative.eval L.m +
      (L.b+2*B)*A^2*R.eval L.p - L.b*B*A^2*R.derivative.eval L.p := by
  have he : R = C (R.coeff 0) + C (R.coeff 1)*X +
      C (R.coeff 2)*X^2 + C (R.coeff 3)*X^3 := by
    convert R.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hr) using 1
    simp [Finset.sum_range_succ]
  dsimp only
  rw [he,show L.H+L.a = L.m-L.v by unfold H m; ring,
    show L.H+L.c = L.m-L.v+L.b by unfold H m c; ring,
    show L.p = L.m+L.b by unfold p m c; ring]
  simp [derivative_mul,derivative_pow]
  ring

/-- Eliminate both pairs of readings once the denominators are cleared. -/
theorem eliminate {A B b d M P M' P' V I J X Y F G : ℝ}
    (ha : 0 < A) (hb : 0 < B)
    (he : b^3*V = (b-2*A)*B^2*M - b*A*B^2*M' + (b+2*B)*A^2*P - b*B*A^2*P')
    (hm : I*A^2*M = A*(d+b)*X) (hp : J*B^2*P = B*d*Y)
    (hm' : I*A^2*M' = (d+b-A)*X + A*(d+b)*F)
    (hp' : J*B^2*P' = (d-B)*Y + B*d*G) :
    let z := Y*(I*A^2)-X*(J*B^2)
    let f := F*(J*B^2)
    let g := G*(I*A^2)
    b^3*I*J*V = b*(z-b*f)-d*(b*(f+g)-2*z) := by
  dsimp only
  apply mul_left_cancel₀ (show A^2*B^2 ≠ 0 by positivity)
  linear_combination A^2*B^2*I*J*he + (b-2*A)*B^2*J*B^2*hm - b*A*B^2*J*B^2*hm' +
    (b+2*B)*A^2*I*A^2*hp - b*B*A^2*I*A^2*hp'

end Window

end
end SPR.N9.Hermite66
