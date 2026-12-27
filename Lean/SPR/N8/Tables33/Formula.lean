import SPR.N8.Panels.Formulas

/-!
# Cleared long interval inequalities for the two remaining words
-/

namespace SPR.N8.Tables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

/-- The price at x has two branches. The third is a common lower
bound on both. The fourth uses it in the weaker linear test at large z.
At the boundary the variable e stands for z + s - 1. -/
inductive Kind
  | first | second | common | far | boundary
  deriving DecidableEq

/-- F/b is the distance E, X/(zM) is the price at x.
The boundary chart lowers just the numerator A₀ of the auxiliary pole. -/
structure Input (R : Type) where
  z : R
  D : R
  t : R
  u : R
  b : R
  F : R
  X : R
  M : R
  A₀ : R

section

variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ]
  [OfNat R 0] [OfNat R 1] [OfNat R 2]

def data (q : Kind) (z D t u m : R) : Input R :=
  let n := 1 + z
  let C := z + D
  let δ := 1 + C
  let f := n ^ 2 + n + 1
  let E := z + m
  let make := fun X M => Input.mk z D t u 1 E X M (X * (C + t) - M * z)
  match q with
  | .first => make (C * n) δ
  | .second => make (C * (n ^ 2 + (n + 1) * m)) (δ * (n + n * m + m ^ 2))
  | .common | .far => make (C * n * f) (δ * (f + (n ^ 2 - 1) * m))
  | .boundary =>
    let e := z
    let d := D
    let s := m
    let b := 1 - s
    let z' := 1 + e - s
    let X := (1 + e + d) * b * (2 + e)
    let M := (2 + e + d) * (1 + s * e)
    ⟨z', s + d, t, u, b, 1 + e, X, M,
      X * t + d * ((2 + e) * b * (2 + 2 * e + d) - z' * (1 + s * e))⟩

namespace Input

variable (r : Input R)

def n := 1 + r.z
def δ := r.n + r.D
def L := r.D + r.t
def U := r.n + r.u
def K := (r.n ^ 2 + r.n + 1) * (1 + 2 * r.u)
def B := (r.n + 2) * (r.n * r.δ + 2 * r.u * (r.δ + r.z))
def Y := r.b * r.z ^ 2 * r.B + r.F * r.D * r.K
def H := r.F * r.n * r.B * r.X * (r.z + r.L) + r.Y * r.M * r.L
def G := r.F * r.z * r.n * r.B * r.A₀
def T := r.D * r.H + r.G
def A := (r.F + r.b * r.L) * (r.H - r.Y * r.A₀)
def R₀ := r.F ^ 2 * r.K * r.A₀
def F₁ := r.H * r.L + r.G

/-- The common scale is b n (D+g) t U H².
W is the difference, P and Q include mutually inverse factors. -/
def W := r.n * (r.A * (r.U * r.H * r.t - r.G * (r.U + r.L)) -
    r.R₀ * r.t * ((r.U * (r.L + r.D) + r.L * r.D) * r.H + r.U * r.G)) -
  r.b * r.L * r.t * r.H * (r.U * r.H - r.G)
def P := r.n * r.A * (r.U + r.L) * r.T
def Q := r.n * r.R₀ * r.U * r.t * r.T

def standard : Row R := ⟨r.W + r.P + r.Q, r.P, r.Q⟩

/-- In the last two charts use the lower bound on the cross term. -/
def linear : Row R :=
  let cost := r.z * r.n * r.B
  let a := cost * r.F₁ * r.G * (r.U + r.L) * r.T
  let b := r.n * r.F * r.K * r.F₁ * (r.F₁ + 2 * r.G) * r.U * r.T * r.t
  let c := r.n * (r.H - cost * r.A₀) * (r.F * cost + r.Y * r.L) *
    (r.U * r.H - r.G) * r.L * r.H * r.t
  ⟨c - a - b, 0, 0⟩

end Input

def formula (q : Kind) (z d t u m : R) : Row R :=
  let r := data q z d t u m
  match q with
  | .far => r.linear
  | _ => r.standard

end

def raw (q : Kind) : Row Expr := formula q (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

end
end SPR.N8.Tables33
