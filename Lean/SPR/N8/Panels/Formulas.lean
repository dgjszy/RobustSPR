import SPR.N8.Gram.Replace

/-!
# Five polynomial comparisons for the auxiliary intersection
-/

namespace SPR.N8.Panels

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue

/-- Four choices of the price at the first endpoint. The last choice
reuses the direct price and a weaker lower bound at the other endpoint. -/
inductive Kind
  | thin | base | improved | direct | far
  deriving DecidableEq

/-- The two amplitude denominators and the three prices after clearing. -/
structure Data (R : Type) where
  z : R
  D : R
  t : R
  U : R
  f : R
  s : R
  y : R
  k : R
  m : R
  X : R

section

variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]

/-- Write E = f/s. In the first two cases the range of m is restricted by
the distance inequality. In the other cases the full unit interval suffices. -/
def data (q : Kind) (z D t u w : R) : Data R :=
  let n := 1 + z
  let c := z + D
  let δ := n + D
  let U := n + u
  let p := n ^ 2 + n + 1
  let B := n * δ * (1 + 3 * u) + 3 * u ^ 2 * (δ + z)
  let k := p * (1 + 3 * u + 3 * u ^ 2)
  let y := z * (n + 2) * B
  let a := n * (n + 2) * B * c
  match q with
  | .thin => ⟨z, D, t, U, z * (1 - D) + c * w, (1 - D) * (1 + w), y, k, 4 * D, a⟩
  | .base => ⟨z, D, t, U, z * (1 - D) + c * w, (1 - D) * (1 + w), y, k, 1, 1⟩
  | .improved => ⟨z, D, t, U, z + w * n, 1 + w, y, k, 1 - D + c * D, a * (1 - D)⟩
  | .direct | .far => ⟨z, D, t, U, z + w * n, 1 + w, y, k, (2 * n + 1) * δ, a * p⟩

namespace Data

variable (d : Data R)

def n := 1 + d.z
def c := d.z + d.D
def L := d.D + d.t
def M := d.n * d.y * d.m
def Y := d.m * (d.z * d.y + d.n * d.D * d.k)
def j := d.n * d.k * d.m
def b := d.z * (d.X * (d.z + d.L) - d.M)
def H := d.f * d.X * (d.z + d.L) + d.s * d.Y * d.L
def G := d.f * d.b
def F := d.L * d.H + d.G
def T := d.D * d.H + d.G

def first := (d.H - d.s * d.b) * (d.f * d.M + d.s * d.Y * d.L) *
  (d.U * d.H - d.G) * d.L * d.H * d.t

/-- Common numerator scale s M F H U t T, as in (257). -/
def usual : Row R :=
  ⟨d.first, (d.f + d.s * d.L) * (d.H * d.M - d.s * d.Y * d.b) * d.G * (d.U + d.L) * d.T,
    d.s * d.j * d.F ^ 2 * d.U * d.t * d.T⟩

/-- For large z we retain W in the second term and 2 C g / D in the cross term.
Use zero for the last two entries to request just the linear comparison. -/
def far [OfNat R 0] : Row R :=
  let J := d.s * d.y * d.m * d.F * d.G * (d.U + d.L) * d.T
  let K := d.s * d.j * d.F * (d.F + 2 * d.G) * d.U * d.t * d.T
  ⟨d.first - J - K, 0, 0⟩

/-- At price 1/c, cancel both the tail t and the common factor L, as in (258). -/
def base : Row R :=
  let Y := d.n * d.y
  let M := d.f * Y
  let Q := d.s * (d.z * d.y + d.n * d.D * d.k)
  let A := M + Q * d.D
  let H := M * (d.c + d.t) + Q * d.c * d.L
  let G := d.z * M * d.t
  let F := d.L * H + G
  ⟨(H - d.s * d.z * Y * d.t) * (M + Q * d.L) * (d.U * H - G) * H,
    (d.f + d.s * d.L) * (d.c + d.t) * A ^ 2 * d.z * d.f * Y ^ 2 * d.c * (d.U + d.L),
    d.s * F ^ 2 * d.k * d.n * d.U * d.c * A⟩

end Data

def formula [OfNat R 0] (q : Kind) (z D t u w : R) : Row R :=
  let d := data q z D t u w
  match q with
  | .base => d.base
  | .far => d.far
  | _ => d.usual

end

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance (n : ℕ) : OfNat Expr n := ⟨Expr.natCast n⟩

def raw (q : Kind) : Row Expr := formula q (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

end
end SPR.N8.Panels
