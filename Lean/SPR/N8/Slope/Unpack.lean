import SPR.N8.Slope.Eliminant
import SPR.N8.Slope.Scalar

/-!
# Reading the packed expression at five real coordinates
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

theorem evaluated {h u t V z : ℝ} (hp : 0 ≤ h) (h1 : h < 1) (up : 0 ≤ u)
    (u1 : u < 1) (tp : 0 ≤ t) (t1 : t < 1) (vp : 0 ≤ V) (zp : 0 ≤ z) :
    0 ≤ form h u t V z :=
  Mixed.sound checked hp h1 up u1 tp t1 vp zp

/-- The expression before the fourth- and sixth-power scale factors cancel. -/
def result (h t x n a w D H L E : ℝ) :=
  let A := n+x
  let B := n*x
  let M := (2*A+D)*H+h*L
  let J := 4*((2*B-A-h*B)*H-L+M)*a^2-4*(1-h)*x*(a*M-x*H)+
    E * H * (a * t - w) * (a * t + 3 * w)
  let J₁ := 4*(w*E+a*(1+A+h*B)-(1-h)*x)
  let P := 2*(n*a-w)*(x*a-w)*(w+t*a)*w*H-4*w*(x-w)*(a*M-(x+w)*H)*(a+w)
  let P₁ := (n*a-w)*(x*a-w)*(w+t*a)+4*w*(x-w)*(a+w)
  J * P₁ + P * J₁

set_option maxHeartbeats 2000000 in
-- The common factors are kept as indeterminates.
theorem packed (h t x n a w k D : ℝ) (hk : x = a * k) :
    result h t x n a (a * w) (delta h n x) (a * H h t w) (a * H h t w * D) (big h n x) =
      a ^ 6 * H h t w * total h t n x w k D := by
  unfold result total early late fee gain M
  generalize delta h n x = Δ
  generalize big h n x = E
  generalize H h t w = J
  rw [hk]
  ring

end Test

end
end SPR.N8.Slope
