import SPR.N8.Certificate.Positive

/-!
# Homogeneous coordinates for the two terminal estimates
-/

namespace SPR.N8.Cap445

noncomputable section

open Lean.Grind.CommRing

/-- The first four rows bound the ratio after the weak pole is removed.
The other five keep the displacement D and the two true odd poles. -/
inductive Chart where
  | near | long | middle | high
  | above | flat | small | low | below
  deriving DecidableEq

namespace Chart

def shifted : Chart → Bool
  | .near | .long | .middle | .high => true
  | _ => false

/-- The common denominator H is shared by s, t and D. L/Q is the upper
bound on the remaining length parameter. -/
structure Data (R : Type) where
  H : R
  S : R
  T : R
  d : R
  L : R
  Q : R

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ]
  [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 5]
  [OfNat R 8] [OfNat R 9] [OfNat R 10] [OfNat R 20] [OfNat R 80] [OfNat R 100]

/-- In the shifted rows the threshold on i is 1/a. The unshifted
threshold on 2i-3w is a/10. All remaining variables are nonnegative. -/
def data (k : Chart) (a u v : R) : Data R :=
  match k with
  | .near => ⟨(1+v)^2, v*(1+v), v^2, 0, 1, 1⟩
  | .long => ⟨1, 1+u, 1, 0, 1, 1⟩
  | .middle =>
    let H := (1+v)^2
    let T := (1+3*v)^2
    ⟨H, (1+3*v)*(1+v)+u*H, T, 0, a*H, a*H+(T-H)⟩
  | .high =>
    let t := 9+v
    ⟨2, 2*(3+u)+3*v, 2*t, 0, a, a+(t-1)⟩
  | .above =>
    let s := 2+4*v+u
    let t := 4+(5*s+8)*v
    ⟨1, s, t, v, 100*s, 80*s+8*a*(s+1)+a*t*s⟩
  | .flat => ⟨1, 2+u, 4, 0, 10*(2+u), 10*(2+u)+a*(3+u)⟩
  | .small => ⟨(1+u)^2, 2*(1+u), 4, 0, 20, 20+a*(3+u)⟩
  | .low =>
    let w := 1+v
    let m := 3+2*v
    ⟨3*w^2, 3*(m+u*w)*w, 3*m^2+2*u*w, 0, 20*v, 4*a+(20+3*a)*v⟩
  | .below =>
    let w := (1+u)*(1+v)
    let m := 3+2*v
    ⟨w^2, m*w, m^2, 0, 20*v, 4*a+(20+3*a)*v⟩

/-- Difference between a rational upper bound c/e and the ratio, with
all homogeneous denominators cleared. Z/W ranges over a closed subinterval. -/
def gap (k : Chart) (d : Data R) (c e Z W : R) : R :=
  let G := d.H+4*d.S-d.d
  let p := (G*d.Q+d.H*d.L)*(d.H*W^2+2*d.S*Z*W+d.T*Z^2)
  let q := (W-Z)*(d.H*W+G*Z)*(d.T*d.Q^2+2*d.S*d.L*d.Q+d.H*d.L^2)
  if k.shifted then c*(d.Q*W-d.L*Z)*p - e*W*q
  else c*W*(2*d.L*d.H+(d.Q+d.L)*d.d)*(d.Q-d.L)*p - 2*e*(d.H*W+d.d*Z)*d.L*q

end

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance (n : ℕ) : OfNat Expr n := ⟨Expr.natCast n⟩

def pieces (k : Chart) : ℕ := if k.shifted then 10 else 8

def formula (k : Chart) (a c e j : ℕ) : Expr :=
  let t : Expr := .var 2
  let Z := Expr.natCast j + Expr.natCast (j+1)*t
  let W := Expr.natCast k.pieces*(1+t)
  k.gap (k.data (.natCast a) (.var 0) (.var 1)) (.natCast c) (.natCast e) Z W

def test (k : Chart) (a c e : ℕ) : Bool :=
  (List.range k.pieces).all fun j => Certificate.Radix.check 3 (k.formula a c e j)

end Chart

end
end SPR.N8.Cap445
