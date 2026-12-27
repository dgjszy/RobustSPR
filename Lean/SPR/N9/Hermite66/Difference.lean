import SPR.N9.Hermite66.Identity
import SPR.N9.Hermite66.StrictWidth

/-!
# Sum of the two certified differences with the actual outer gap
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

def factor := L.b^3 * L.denom L.a * L.denom L.c
def price := L.H*L.U^2*L.h

theorem factor_pos : 0 < L.factor := mul_pos
  (mul_pos (pow_pos L.bp _) (L.denom_pos L.ap)) (L.denom_pos L.cpos)

theorem price_pos : 0 < L.price := mul_pos (mul_pos L.Hpos (pow_pos L.Upos _)) L.hpos

private theorem scalar {a b c M D J r z f g B d : ℝ}
    (h : b^3*D*J*r = b*(z-b*f)-d*(b*(f+g)-2*z)) :
    let R := c*a*D*J
    B*b*(R*b^2-M*(z-b*f))+d*(R*b^3+M*B*(b*(f+g)-2*z)) =
      b^3*D*J*((B+d)*c*a-B*M*r) := by
  dsimp only
  linear_combination B*M*h

theorem difference {W R : ℝ[X]} {l : ℝ} (h : L.Fits W R l) (s : Bool) :
    (L.H+L.c)*L.b*L.residual s false W + (l-L.p)*L.residual s true W =
      L.factor*((l-L.v)*L.c*(if s then 0 else W.eval L.h) -
        (L.H+L.c)*L.price*R.eval L.v) := by
  have he := scalar (a := if s then 0 else W.eval L.h) (c := L.c)
    (B := L.H+L.c) (M := L.price) (L.identity h)
  rw [show L.H+L.c+(l-L.p) = l-L.v by unfold H p; ring] at he
  cases s <;> simpa only [residual,factor,price,Bool.false_eq_true,if_false,if_true,
    mul_zero,zero_mul] using he

end Window

end
end SPR.N9.Hermite66
