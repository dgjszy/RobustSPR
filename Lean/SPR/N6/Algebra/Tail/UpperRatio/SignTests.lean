import SPR.N6.Algebra.Tail.UpperRatio.Quadratics
import SPR.N6.Algebra.Tail.UpperRatio.DigitSign

/-! The two gap orders and the sign tests at the unique frequency cut.
All test expressions are built from the original four weights. -/
namespace SPR.N6.Tail.UpperRatio
open Lean.Grind.CommRing DigitSign ExprValue SyntaxBounds

inductive Entry where
  | constant | linear | square | before | contact | after
  deriving DecidableEq, Repr

/-- If the larger side gap lies across the frequency interval, subdivide it. -/
def cut (low leftLarge : Bool) : Bool := low == leftLarge

def entry {R : Type} [Add R] [Mul R] [Pow R ℕ] [OfNat R 2]
    (p : Quad R) (T H : R) : Entry → R
  | .constant => p.constant
  | .linear => p.linear
  | .square => p.square
  | .before => 2*p.constant*H+p.linear*T
  | .contact => p.constant*H^2+p.linear*T*H+p.square*T^2
  | .after => p.linear*H+2*p.square*T

/-- Normalize the smaller side gap and the constant width to one. -/
def chart {R : Type} [Add R] [Sub R] [Mul R] [Neg R] [Pow R ℕ] [OfNat R 1] [OfNat R 2]
    (low leftLarge : Bool) (i : Entry) (A k f y z : R) : R :=
  let e := if leftLarge then 1+k else 1
  let g := if leftLarge then 1 else 1+k
  let p := quadratic low A e f g (widths A e f g 1 y z)
  entry p (2+k) (if low then (A+e)*k else k) i

local instance : Add Expr := ⟨Expr.add⟩
local instance : Sub Expr := ⟨Expr.sub⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Neg Expr := ⟨Expr.neg⟩
local instance : Pow Expr ℕ := ⟨Expr.pow⟩
local instance (n : ℕ) : OfNat Expr n := ⟨Expr.num n⟩

/-- The positive multiplier clears the four sign tests with a negative raw coefficient. -/
def testExpr (low leftLarge : Bool) (i : Entry) (multiply : Bool) : Expr :=
  let A := Expr.var 0
  let k := Expr.var 1
  let v := chart low leftLarge i A k (.var 2) (.var 3) (.var 4)
  if multiply then (2+A*k)^6*v else v

def needed (low leftLarge : Bool) : Entry → Bool
  | .constant | .square => true
  | .linear => !(cut low leftLarge)
  | _ => cut low leftLarge

/-- Select the checks that need the strictly positive multiplier. -/
def multiplier (low leftLarge : Bool) (i : Entry) : Bool :=
  (i == .square && (low || !leftLarge)) || (i == .after && !low && !leftLarge)


section Interpretation
variable {R : Type} [CommRing R] (v : ℕ → R)

private lemma vadd (a b : Expr) : value v (a+b) = value v a + value v b := rfl
private lemma vsub (a b : Expr) : value v (a-b) = value v a - value v b := rfl
private lemma vmul (a b : Expr) : value v (a*b) = value v a * value v b := rfl
private lemma vneg (a : Expr) : value v (-a) = -value v a := rfl
private lemma vpow (a : Expr) (n : ℕ) : value v (a^n) = value v a ^ n := rfl
private lemma vone : value v (1 : Expr) = 1 := by change ((1 : ℤ) : R) = 1; simp
private lemma vtwo : value v (2 : Expr) = 2 := by change ((2 : ℤ) : R) = 2; norm_num

private def mapWidth (w : Width Expr) : Width R := ⟨value v w.mass, value v w.left, value v w.right⟩
private def mapQuad (p : Quad Expr) : Quad R := ⟨value v p.constant, value v p.linear, value v p.square⟩

private theorem vwidth (A e f g x y z : Expr) :
    mapWidth v (widths A e f g x y z) =
      widths (value v A) (value v e) (value v f) (value v g) (value v x) (value v y) (value v z) := by
  simp only [mapWidth, widths, vadd, vmul, vpow, vtwo]

private theorem vquad (lo : Bool) (A e f g : Expr) (w : Width Expr) :
    mapQuad v (quadratic lo A e f g w) =
      quadratic lo (value v A) (value v e) (value v f) (value v g) (mapWidth v w) := by
  cases lo <;> simp only [mapWidth, mapQuad, quadratic, ite_true, Bool.false_eq_true, ite_false,
    vadd, vsub, vmul, vpow, vneg, vtwo]

private theorem ventry (p : Quad Expr) (T H : Expr) (i : Entry) :
    value v (entry p T H i) = entry (mapQuad v p) (value v T) (value v H) i := by
  cases i <;> simp only [entry, mapQuad, vadd, vmul, vpow, vtwo]

/-- Interpreting the test syntax recovers the original arithmetic expression
over either the reals or the integers. -/
theorem interpret_test (lo order : Bool) (i : Entry) (m : Bool) :
    value v (testExpr lo order i m) =
      (if m then (2+v 0*v 1)^6 else 1) * chart lo order i (v 0) (v 1) (v 2) (v 3) (v 4) := by
  cases m <;> cases lo <;> cases order <;>
    simp only [testExpr, chart, Bool.false_eq_true, ite_false, ite_true, one_mul, ventry,
      vquad, vwidth, vadd, vmul, vpow, vtwo, vone, value] <;> norm_num
end Interpretation

end SPR.N6.Tail.UpperRatio
