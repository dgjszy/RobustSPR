import SPR.N9.Hermite66.Gaps
import SPR.N8.Middle.Width

/-!
# The actual numerator and its differentiated readings
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)

/-- Distances to the first contact and between the contacts. -/
structure Window where
  u : ℝ
  v : ℝ
  h : ℝ
  a : ℝ
  b : ℝ
  up : 0 < u
  uv : u < v
  vh : v < h
  ap : 0 < a
  bp : 0 < b

namespace Window
variable (L : Window)

abbrev c := L.a + L.b
abbrev H := L.h - L.v
abbrev U := L.h - L.u
abbrev m := L.h + L.a
abbrev p := L.h + L.c

def basis (i j k : ℕ) : ℝ[X] :=
  X^i * (X-C L.u)^(1-j) * (X-C L.v)^(1-k)

def denom (x : ℝ) := (L.H+x)^2*(L.U+x)^3*(L.h+x)^2

def val (W : ℝ[X]) (x : ℝ) :=
  x * W.eval (L.h+x) * ((L.H+x)*(L.U+x)*(L.h+x))

def slope (W : ℝ[X]) (x : ℝ) :=
  let V := L.H+x
  let U := L.U+x
  let T := L.h+x
  let J := V*U*T
  W.eval T * J + x * ((derivative W).eval T * J -
    W.eval T * (3*U*T + 2*V*T + V*U))

/-- Two tests linear in W. The factors at the opposite node account for
the two missing powers of t-v in each denominator. -/
def residual (s t : Bool) (W : ℝ[X]) :=
  let M := L.H*L.U^2*L.h
  let A := L.denom L.a * (L.H+L.a)^2
  let B := L.denom L.c * (L.H+L.c)^2
  let z := L.val W L.c*A-L.val W L.a*B
  let f := L.slope W L.a*B
  let g := L.slope W L.c*A
  let R := if s then 0 else L.c*W.eval L.h*L.denom L.a*L.denom L.c
  if t then R*L.b^3+M*(L.H+L.c)*(L.b*(f+g)-2*z)
  else R*L.b^2-M*(z-L.b*f)

end Window

end
end SPR.N9.Hermite66
