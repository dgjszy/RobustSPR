import SPR.N9.SplitGain.Band

/-!
# The denominator-free six-variable price for a given pair count
-/

namespace SPR.N9.Narrow

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone SplitGain.Cap

namespace Price

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def slope (s j k B z a V X e u p d : R) :=
  ((N 1 + B) * z * a + B * (k * V + j * X) * d * a + B * e * d * z) * u + s * B * p * d * z * a

def rate (j k B E F C z X V L d D e a : R) :=
  B * E * (F + k * C + j * (z * X ^ 2 + (N 1 - V) * X) * L - j * d * D * X) +
    e * (E * L - d * (L - B * F) * a ^ 3)

def calcPrice (s j k B V p n e X r : R) (g : ℕ) (E : R) :=
  let d := N 1 - B
  let z := N 1 - B * V
  let a := N 1 + B * n
  let u := N 1 + s * B * p
  let L := N 2 + p * d
  let D := N 2 * (p - n)
  let F := L * V - z * D
  let C := V * (L - d * D)
  let A := V + e - n
  let l := slope s j k B z a V X e u p d
  let T := rate j k B E F C z X V L d D e a
  N 6 * T * u ^ 2 * a + N 3 * B * (L * (N 2 * p - (N 1 + B) * V) * (N 1 + p) + N 2 * p * d * F) *
    E * u * a * s -
    N 2 * B * L * E * u * a * s * A * (N 1 + B) * (N 1 + p) -
    N 2 * L * A * (N 3 - N 2 * r) * (E * u ^ 2 * a - d * z ^ g * (z + B * j * (V - X)) * l)

def price (s j k g : ℕ) (B V r w h y : R) :=
  let p := V * r
  let n := p * w
  calcPrice (N s) (N j) (N k) B V p n (N 4 * n * h) (V * y) r g
    (N 1 + h * ((N 1 + B * n) ^ 4 - N 1))

end

def expr (s j k g : ℕ) := price s j k g (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def turn (i : ℕ) (e : Expr) := (Cross.Split.changeAt i (.var i) (N 1 + .var i) e).top

def cube (d : ℕ) (e : Expr) :=
  turn 5 (turn 4 (turn 3 (turn 2 (turn 1 (turn 0 e))))) * (N 1 + .var 5) ^ d

def test (s j k g d : ℕ) := Radix.check 6 (cube d (expr s j k g))

end Price

end
end SPR.N9.Narrow

