import SPR.N9.Short66.Form

/-!
# Substitute bounded coordinates and elevate the five degrees
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

open SPR.N6.Tail.SyntaxBounds

def target (s : Zone) (t : Bool) : Fin 5 → ℕ :=
  match s, t with
  | .seven, true => ![13,5,10,10,11]
  | .seven, false => ![11,5,6,6,9]
  | .six, true => ![13,5,9,8,11]
  | .six, false => ![11,5,6,7,9]

def width : Zone → ℕ
  | .seven => 8
  | .six => 9

def base (s : Zone) (t : Bool) := raw s t (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4)

def stretched (s : Zone) (t : Bool) :=
  let b := (changeAt 0 (N (width s)*(.var 0 : Expr)) (N 9) (base s t)).top
  (changeAt 4 (N 9*(.var 4 : Expr)) (N 8) b).top

def pad (e : Expr) (i d : ℕ) : Expr :=
  let n := d - syntaxDegree e i
  e * (N 1 + N 0 * (.var i : Expr)^n)

def start (s : Zone) (t : Bool) :=
  let d := target s t
  let e := stretched s t
  pad (pad (pad (pad (pad e 0 (d 0)) 1 (d 1)) 2 (d 2)) 3 (d 3)) 4 (d 4)

def test (s : Zone) (t : Bool) := project 5 (start s t)

end
end SPR.N9.Short66
