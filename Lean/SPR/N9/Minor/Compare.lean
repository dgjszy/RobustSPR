import SPR.N9.Minor.Input

/-!
# Two unweighted bounds on each column
-/

namespace SPR.N9.Minor

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def gap (s i : ℕ) (x y z e : R) :=
  let j := read s i x y z e
  dens 2 x y z (N 1 + e) ^ 2 * j.c - e ^ 2 * dens 2 x y z e * j.a

def lower (s i : ℕ) (x y z e : R) :=
  (read s i x y z e).c - e ^ 2 * x ^ 2

def good (s i : ℕ) : Bool :=
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  let e := Expr.var 3
  Radix.check 4 (gap s i x y z e) && Radix.check 4 (lower s i x y z e)

set_option maxHeartbeats 5000000 in
-- Include all six powers and the three multiplicities of the middle pole.
theorem all_good : ((List.range 3).all fun s ↦
    (List.range 6).all fun i ↦ good s i) = true := by decide +kernel

namespace Site

variable (L : Site)

def direct : ℕ → ℝ
  | 0 => L.x
  | 1 => L.y
  | 2 => L.z
  | _ => L.e

def den := dens 2 L.x L.y L.z (1 + L.e)
def base := dens 2 L.x L.y L.z L.e

def Reaches (j : Jet ℝ) : Prop :=
  L.e ^ 2 * L.base * j.a ≤ L.den ^ 2 * j.c ∧ 0 < j.c

theorem reaches {s i : ℕ} (hs : s < 3) (hi : i < 6) :
    L.Reaches (read s i L.x L.y L.z L.e) := by
  have hg := all_good
  simp only [List.all_eq_true,List.mem_range] at hg
  have hh := hg s hs i hi
  simp only [good,Bool.and_eq_true] at hh
  have hn : ∀ i, 0 ≤ L.direct i := by
    intro k
    match k with
    | 0 => exact L.xp.le
    | 1 => exact L.yp.le
    | 2 => exact L.zp.le
    | _+3 => exact L.ep.le
  have ha := Radix.sound hh.1 L.direct hn
  have hb := Radix.sound hh.2 L.direct hn
  constructor
  · have hk := sub_nonneg.mp (show 0 ≤ gap s i L.x L.y L.z L.e from ha)
    simpa only [den,base,N,Nat.cast_one] using hk
  · exact lt_of_lt_of_le (mul_pos (pow_pos L.ep 2) (pow_pos L.xp 2))
      (sub_nonneg.mp (show 0 ≤ lower s i L.x L.y L.z L.e from hb))

end Site
end
end SPR.N9.Minor

