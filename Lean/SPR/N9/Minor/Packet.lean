import SPR.N9.Cross.Cone

/-!
# Homogeneous values, slopes and two repeated divided differences
-/

namespace SPR.N9.Minor

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

structure Jet (R : Type) where
  a : R
  b : R
  c : R
  d : R

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def dens (s : ℕ) (x y z u : R) :=
  (N 1 + u * x) ^ 2 * (N 1 + u * y) ^ s * (N 1 + u * z) ^ 2

def grad (s : ℕ) (x y z u : R) :=
  let a := N 1 + u * x
  let b := N 1 + u * y
  let c := N 1 + u * z
  N 2 * a * x * b ^ s * c ^ 2 + a ^ 2 * N s * y * b ^ (s - 1) * c ^ 2 + a ^ 2 * b ^ s * N 2 * c * z

/-- The letters represent the readings at 0, 1, 1+e in the normalized coordinate.
The common factors use two copies of each pole even if the middle pole cancels. -/
def read (s i : ℕ) (x y z e : R) : Jet R :=
  let f := N 1 + e
  let a := N 1 + f * y
  let b := N 1 + e * y
  let m := dens s x y z f
  let h := dens s x y z e
  let n := grad s x y z f
  let l := grad s x y z e
  let w := N 2 * x + N s * y + N 2 * z
  let p := m ^ 2 - h * (m * N (if i < 2 then 1 else 0) + n * N (if i = 0 then 1 else 0))
  let q := f ^ i * m ^ 2 - m * (N (if i = 0 then 1 else 0) + f * N (if i = 1 then 1 else 0))-
    f * n * N (if i = 0 then 1 else 0)
  let u := h ^ 2 * f ^ i - h - e * (l + h * N i)
  let r := h * ((e * w - N 1) * f ^ i + e * N i * f ^ (i - 1)) + N 1
  ⟨p * a ^ (4 - 2 * s) * b ^ (2 - s),q * a ^ (4 - 2 * s),u * b ^ (4 - 2 * s),r * b ^ (2 - s)⟩

def mix (e : R) (v w : Jet R) :=
  v.b * w.c - (N 1 + e) ^ 2 * v.a * w.d

def raw (s t i j : ℕ) (x y z e : R) :=
  mix e (read s i x y z e) (read t j x y z e)

def pair (s t i j : ℕ) (x y z e : R) :=
  raw s t i j x y z e + raw t s i j x y z e+
  raw s t j i x y z e + raw t s j i x y z e

end

def unpriced (s t i j : ℕ) : Expr :=
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  pair s t i j (x + y + z) (y + z) z (Expr.var 3)

end
end SPR.N9.Minor

