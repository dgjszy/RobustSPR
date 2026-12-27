import SPR.N8.Small33.Coefficients

/-!
# A quadratic in the even sum gap, with four remaining variables
-/

namespace SPR.N8.AngularTables33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [OfNat R 0] [OfNat R 1]
  [OfNat R 2] [OfNat R 4]

/-- The factor two in u clears the bound on the odd shift. -/
def expression (z C H w u e f : R) : R :=
  let K := 1 + z + C
  let J := K * (C + w)
  let L := 2 + 4 * w + w ^ 2
  let X := C * (C + H) * (1 + C + H)
  let Y := C + w * H
  let T := 2 * J + ((z + H) * u * K + 2 * z * C) * w
  L * (X * e ^ 2 + (H * e + f) * f) * Y * J ^ 2 -
    (1 + w) * X * T * e * (Y * e * J + w * (f * (J + C * z * w) + H * e * C * z * w))

/-- The middle coefficient uses four times the midpoint value. -/
def control (high : Bool) (D b H w : R) : R × R × R :=
  let z := (1 - D) * b
  let C := z + D
  let u := if high then 1 else 2 * D
  let e := C * (1 + z + C) + (1 + z) * z
  let f := z * C * (1 + z + C)
  let a := expression z C H w u e 0
  let c := expression z C H w u e f
  let mid := expression z C H w u (2 * e) f
  (a, mid - a - c, c)

/-- Degree elevation in w by one leaves the sign unchanged. -/
def test (high : Bool) (D b H w : R) : R × R × R :=
  let t := control high D b H w
  (t.1, t.2.1, (1 + w) * t.2.2)
end

def rows (high : Bool) : Expr × Expr × Expr :=
  test high (.var 0) (.var 1) (.var 2) (.var 3)

open Small33 (unit)
def region (high : Bool) : Region :=
  ⟨if high then ⟨1, 2, 2⟩ else ⟨0, 1, 2⟩, unit, unit, unit⟩

end
end SPR.N8.AngularTables33
