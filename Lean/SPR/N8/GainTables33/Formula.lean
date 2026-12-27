import SPR.N8.Panels.Formulas

/-!
# Four coefficient regions for the short translated pivot
-/

namespace SPR.N8.GainTables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

inductive Kind
  | small | mid | large | edge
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
  [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 4]

/-- The first two prices use m = n D w / ((1-D)(1+w)).
The third uses m = w / (1 + w). -/
def data (q : Kind) (z D t u w : R) : Input R :=
  let n := 1 + z
  let C := z + D
  let f := n ^ 2 + n + 1
  let make := fun b F X M => Input.mk z D t u b F X M (X * (C + t) - M * z)
  match q with
  | .small => make ((1 - D) * (1 + w)) (z * (1 - D) + C * w) C (4 * D)
  | .mid => make ((1 - D) * (1 + w)) (z * (1 - D) + C * w) z C
  | .large => make (1 + w) (z + n * w) (C * f) ((2 * n + 1) * (n + D))
  | .edge =>
    let X := C * f * (n + 1) ^ 2
    let M := (2 * n + 1) * (n + D) * (n + 1) ^ 2
    ⟨z, D, t, u, 1 + w, z + n * w, X, M, X * (C + t) - z * M - f * (z * n - 1) ^ 2⟩

namespace Input

variable (r : Input R)

def n := 1 + r.z
def δ := r.n + r.D
def L := r.D + r.t
def U := r.n + r.u
def K := (r.n ^ 2 + r.n + 1) * (r.n + 2 * r.z * r.u + 2 * r.u ^ 2)
def B := (r.n + 2) * r.U * (r.n * r.δ + 2 * r.u * (r.δ + r.z))
def Y := r.b * (r.z ^ 2 * r.B + r.n * r.D * r.K)
def H := r.F * r.n * r.B * r.X * (r.z + r.L) + r.Y * r.M * r.L
def G := r.F * r.z * r.n * r.B * r.A₀
def T := r.D * r.H + r.G
def A := (r.F + r.b * r.L) * (r.H - r.Y * r.A₀)
def R₀ := r.b * r.F * r.n * r.K * r.A₀
def F₁ := r.H * r.L + r.G

/-- The common scale is b n (D+g) t U H².
W is the difference, P and Q include mutually inverse factors. -/
def W := r.n * (r.A * (r.U * r.H * r.t - r.G * (r.U + r.L)) -
    r.R₀ * r.t * ((r.U * (r.L + r.D) + r.L * r.D) * r.H + r.U * r.G)) -
  r.b * r.L * r.t * r.H * (r.U * r.H - r.G)
def P := r.n * r.A * (r.U + r.L) * r.T
def Q := r.n * r.R₀ * r.U * r.t * r.T

def standard : Row R := ⟨r.W + r.P + r.Q, r.P, r.Q⟩


end Input

def formula (q : Kind) (z D t u w : R) : Row R := (data q z D t u w).standard

end

def raw (q : Kind) : Row Expr := formula q (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

end
end SPR.N8.GainTables33
