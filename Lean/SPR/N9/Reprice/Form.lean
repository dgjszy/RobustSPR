import SPR.N9.PairCone.Arm

/-!
# A displaced pole in the two remaining endpoint comparisons
-/
namespace SPR.N9.Reprice
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone
open PairCone

/-- A base width, one pole, and the two-pole product. -/
inductive Lane
  | base | one | two

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- Move just the pole in the odd term. The Newton expansion still uses i. -/
def raw (l : Lane) (right : Bool) (c D t w r j I : R) :=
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
  let A := c*L*S - (L+d)*W
  let B := (a+c)*v + w*y
  let K := (a+c)*S - W
  let T := U*V*B
  let J := w*U*y*V
  let m := v+I
  let l₁ := Z+I
  let n := V+I
  let K₁ := m*l₁*K + m*T + Z*J
  let R₁ := (d+L)*Z + c*L
  match l with
  | .base => c*L*(d+I)*(m*l₁*n*K-I*K₁) - a*A*Z*m*l₁*n
  | .one => c*d*L*M*(d+I)*K₁ - a*A*R₁*m*l₁*n
  | .two =>
    let K₂ := K₁*m*l₁+n*(m*(m*T+Z*J)+J*Z*l₁)
    let F := R₁*(d+I)*l₁ + L*M*((Z+c)*l₁+d*c)
    c*d*L*M*(M+I)*(d+I)^2*K₂ - a*A*F*m^2*l₁*n^2
end

def start (l : Lane) (right : Bool) :=
  raw l right (N 1 : Expr) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def cone (l : Lane) (right : Bool) := chart (start l right)

end
end SPR.N9.Reprice
