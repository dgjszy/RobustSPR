import SPR.N9.Middle.Form

/-!
# Sparse nonnegative weights on the five-dimensional cube
-/
namespace SPR.N9.Middle
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

abbrev DataList := List (ℕ × ℕ)

/-- The first list is the excess over the constant price weight one. -/
def marks : ℕ → Bool → Bool → DataList × DataList
  | 0,false,false => ([(14,1),(15,1),(30,1)],[(7,1),(15,1),(23,1),(31,2)])
  | 0,false,true => ([],[(23,1),(31,1)])
  | 0,true,false => ([],[(7,1),(15,1),(23,1),(31,1)])
  | 0,true,true => ([],[(23,1),(31,1)])
  | 1,false,false => ([(12,1),(13,1),(14,2),(28,1),(30,2)],
      [(5,1),(13,1),(15,1),(21,1),(29,2),(31,3)])
  | 1,false,true => ([],[(21,1),(29,1)])
  | 1,true,false => ([(0,1),(8,2),(12,3),(14,3),(16,1),(24,2),(28,3),(30,3)],
      [(5,1),(7,1),(13,1),(15,1),(21,1),(23,1),(29,1),(31,1)])
  | 1,true,true => ([(1,1),(9,2)],[(21,1),(23,1),(29,1)])
  | _,false,false => ([(12,2),(14,1),(28,2)],[(13,1),(15,1),(29,3)])
  | _,false,true => ([],[])
  | _,true,false => ([(12,3),(14,1),(28,3),(30,1)],
      [(5,1),(13,1),(15,1),(21,1),(29,1),(31,1)])
  | _,true,true => ([],[(21,1)])

section
variable {R : Type} [Add R] [Sub R] [Mul R] [NatCast R]

def coord (n i : ℕ) (x : R) := if n.testBit i then x else N 1 - x

def interpolate (x b u m r : R) : DataList → R
  | [] => N 0
  | (i,w) :: s =>
    N w * coord i 4 x * coord i 3 b * coord i 2 u * coord i 1 m * coord i 0 r +
      interpolate x b u m r s
end

def basic (k : ℕ) (e l : Bool) :=
  let m := Expr.var 3
  let n := if k = 0 then N 2 else N 1
  let d := if k = 0 then N 1 else m
  total e l (.var 0) (.var 1) (.var 2) m (.var 4) n d (.var 5) (.var 6)

def chart (k : ℕ) (e l : Bool) :=
  let b := Expr.var 1
  let u := Expr.var 2
  let m := Expr.var 3
  let p := basic k e l
  match k with
  | 0 => subAt 3 m (N 2) (subAt 2 ((N 3 - N 4 * m) * u) (N 1) p)
  | 1 => subAt 3 (N 2 + m) (N 4) p
  | _ => subAt 3 (N 3 + m) (N 4) (subAt 1 ((N 5 - N 4 * m) * b) (N 2) p)

def combined (k : ℕ) (e l : Bool) :=
  let f := interpolate (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4)
  let w := marks k e l
  subAt 6 (f w.2) (N 1) (subAt 5 (N 1 + f w.1) (N 1) (chart k e l))

def check (k : ℕ) (e l : Bool) :=
  Radix.check 5 (turn 4 (turn 3 (turn 2 (turn 1 (turn 0 (combined k e l))))))
end
end SPR.N9.Middle
