import SPR.N9.PairCone.Spread

/-!
# Three homogeneous comparisons for the terminal pair
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

/-- A base width, one pole, and the two-pole product. -/
inductive Lane
  | base | one | two

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- The multiplier of the odd term is constant in the endpoint charts.
In the regular chart its second extremal value is affine in the frequency. -/
def raw (l : Lane) (right finite : Bool) (c D t w r j I : R) :=
  let d := D + c
  let a := t + w
  let b := a + r + j
  let u := t + c
  let U := b + c
  let v := d + t
  let V := d + b
  let L := a + c + r
  let M := d + a + r
  let Z := if right then V else v
  let y := if right then U else u
  let S := u*U + u*y + U*y + D*(u+U+y) + D^2
  let W := u*U*y
  let A := (if finite then b^2 else N 1) * (c*L*S - (L+d)*W)
  let p := if finite then a else N 0
  let Q := if finite then b*(r+j) else N 1
  let B := (a+c)*v + w*y
  let K := Q*((a+c)*S - W) + p*U*V*B
  let C := Q*B + p*((V-Z)*B + w*y*Z)
  let n := (Q + p*(V-v))*w
  let T := U*V*C
  let J := n*U*y*V
  let K₁ := v*Z*K + v*T + Z*J
  let R₁ := (d+L)*Z + c*L
  let H := c*d^2*L*M
  match l with
  | .base => c*d*L*K - a*Z*A
  | .one => H*K₁ - a*R₁*A*v*Z*V
  | .two =>
    let Q₂ := (v+I)*(Z+I)*K₁ + V*(v+I)*(v*T+Z*J) + V*Z^2*J
    let F := R₁*(d+I)*(Z+I) + L*M*((Z+c)*(Z+I)+d*c)
    H*(d+I)*(M+I)*Q₂ - a*A*V*v*Z*(V+I)*(v+I)*F
end

def start (l : Lane) (right finite : Bool) :=
  raw l right finite (N 1 : Expr) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def cone (l : Lane) (right finite : Bool) := chart (start l right finite)

end
end SPR.N9.PairCone
