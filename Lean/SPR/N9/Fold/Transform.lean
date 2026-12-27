import SPR.N9.Fold.Weights

/-!
# Two coordinate substitutions before applying the same closed cube test
-/
namespace SPR.N9.Fold
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

def half (hi r l : Bool) := subAt 5 (N 1) (N 2) (source hi r l)
def lower (r l : Bool) :=
  let a := Expr.var 1
  let b := Expr.var 2
  let Y := Expr.var 3
  let e := subAt 1 (N 1 - N 2 * b * Y * (N 1 - a)) (N 1) (half false r l)
  let f := subAt 3 (Y ^ 2) (N 1) e
  let g := subAt 4 Y (N 1) f
  subAt 2 b (N 2) g

def higher (r l : Bool) :=
  let a := Expr.var 1
  let t := Expr.var 2
  let Y := Expr.var 3
  let e := subAt 4 (N 4 * Y * (N 1 + Y)) (N 1 + N 6 * Y + Y ^ 2) (half true r l)
  let f := subAt 2 (N 1) (N 1 + t) e
  let g := subAt 3 (N 1 - a * t ^ 2 * Y) (N 1) f
  subAt 2 (N 3 + N 4 * t) (N 7) g

def blend (hi r l : Bool) :=
  let m := N 1 + linear (premium hi r l) (.var 0 : Expr) (.var 1) (.var 2) (.var 3)
  let n := (support hi r l).read (.var 0 : Expr) (.var 1) (.var 2) (.var 3)
  subAt 7 n (N 1) (subAt 6 m (N 1) (if hi then higher r l else lower r l))

def check (hi r l : Bool) :=
  Radix.check 4 (turn 3 (turn 2 (turn 1 (turn 0 (blend hi r l)))))
end
end SPR.N9.Fold
