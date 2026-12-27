import SPR.N8.Certificate.Project

/-!
# Scaled polynomials for the displaced reading and the chord

x = 120A. The common scale 240 clears the affine cutoffs in all
three ranges. In the upper region w/(1-w) is the excess over the cutoff.
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance : NatCast Expr := ⟨Expr.natCast⟩

inductive Mode
  | slow
  | wide
  | narrow
  deriving DecidableEq

open Mode

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def N (n : ℕ) : R := (n : R)
def scale : R := N 240

def eMax (k : Mode) (x : R) := if k = narrow then N 16*x-N 2850 else N 720

def cut (k : Mode) (x : R) :=
  match k with
  | slow => N 1680
  | narrow => N 3840-N 13*x
  | wide => N 888+N 2*x

def denom (k : Mode) (a : R) := if k = slow then N 1 else N 2*a-scale

/-- Numerator of the curvature lower bound, denominator (240q)². -/
def floorU (k : Mode) (a : R) :=
  let d : R := scale
  let q := denom k a
  if k = slow then N 2 * (a - d) ^ 2 else
    N 2 * ((a - d) * (a - N 3 * d) * q ^ 2 + N 4 * (a - d) * a * d * q + a ^ 2 * d ^ 2)

/-- Numerator of the slope lower bound, denominator 240q. -/
def floorG (k : Mode) (a : R) :=
  if k = slow then N 2 * a - scale else N 2 * ((a - scale) * denom k a + a * scale)

/-- The displaced-point curvature bound, including the early denominator ratio. -/
def low (k : Mode) (i : ℕ) (x y o w : R) :=
  let d : R := scale
  let a := N 2*x
  let e := eMax k x*y
  let b := d+(a-d)*o
  let L := cut k x*w
  let p := a+e
  let m : R := N (4-i)
  let n : R := N (3-i)
  let V := m*n*d^2-N 2*(p-b)*(n*d+b)+N 2*L*(n*d-p+b)
  let z := N 3*a+N 5*e
  let f := if k = slow then z*(z-N 3*d) else (z*denom k a-N 3*a*d)^2
  N 2 * floorU k a * (z + N 3 * L) * (z - N 3 * d) * z ^ 4-
    N 25 * e * f * (z - N 3 * b) * V * (z - N 3 * d) ^ (2 - i) * z ^ i

/-- The curvature/slope ratio after using the last chord. -/
def high (k : Mode) (x y w : R) :=
  let d : R := scale
  let a := N 2*x
  let e := eMax k x*y
  let p := a+e
  let r := N 3*d-e
  let v := N 1-w
  let L := cut k x*v+d*w
  let B := L-(p-d)*v
  let V := (N 12*d^2-N 2*e*(N 3*d+a))*v+N 2*L*r
  let q := denom k a
  floorU k a * (p * L * v + (L + r * v) * B) + (floorG k a * B - p * L * q) * V * q

end

def small (k : Mode) (i : ℕ) := low k i (.var 0 : Expr) (.var 1) (.var 2) (.var 3)
def large (k : Mode) := high k (.var 0 : Expr) (.var 1) (.var 3)

def unit : Span := ⟨0,1,1⟩
def interval : Mode → Span
  | slow => ⟨280,960,1⟩
  | wide => ⟨198,960,1⟩
  | narrow => ⟨186,198,1⟩

def box (k : Mode) (s : Span) : Region := ⟨interval k,s,unit,unit⟩

end Test

end
end SPR.N8.TailPeak
