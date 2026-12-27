import SPR.N9.Minor.Price

/-!
# Static comparison tables evaluated by the kernel
-/

namespace SPR.N9.Minor

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

/-- A weight is stored as (exponent key, coefficient) with four base-32 digits.
Every such list defines a nonnegative polynomial on the orthant. -/
abbrev Weight := List (ℕ × ℕ)

def weight {R : Type} [Add R] [Mul R] [Pow R ℕ] [NatCast R]
    (x y z e : R) : Weight → R
  | [] => N 0
  | (k,a)::w =>
    N a * x ^ (k / 32768) * y ^ (k / 1024%32) * z ^ (k / 32%32) * e ^ (k%32) + weight x y z e w

structure Advice where
  scale : ℕ
  item : ℕ → Weight

def test (s t m i j : ℕ) (g : Advice) :=
  let u := Expr.var 0
  let v := Expr.var 1
  let z := Expr.var 2
  let e := Expr.var 3
  Radix.check 4 (residual s t m i j g.scale (u + v + z) (v + z) z e
    (fun n ↦ e ^ 3 * weight u v z e (g.item n)))

def approved (s t m : ℕ) (g : Advice) :=
  decide (0 < g.scale) && (List.range 5).all fun i ↦
    (List.range 5).all fun j ↦ decide (j < i) || test s t m i j g

end
end SPR.N9.Minor

