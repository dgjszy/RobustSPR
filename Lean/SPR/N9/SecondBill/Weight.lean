import SPR.N9.Radial.Chart

/-!
# Separate positive factors before packing polynomial coefficients
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

/-- Exponents of the four strictly positive chart factors, in order
1+D, 1+x, t+R+1 and 1+y. -/
structure Weight where
  d : ℕ
  x : ℕ
  m : ℕ
  y : ℕ

namespace Weight

def code (a : Weight) : Expr :=
  (N 1 + .var 0)^a.d * (N 1 + .var 1)^a.x *
    (.var 2 + .var 3 + N 1)^a.m * (N 1 + .var 4)^a.y

def plus (a b : Weight) : Weight := ⟨a.d+b.d,a.x+b.x,a.m+b.m,a.y+b.y⟩
def times (a : Weight) (n : ℕ) : Weight := ⟨a.d*n,a.x*n,a.m*n,a.y*n⟩
def meet (a b : Weight) : Weight := ⟨min a.d b.d,min a.x b.x,min a.m b.m,min a.y b.y⟩
def rest (a b : Weight) : Weight := ⟨a.d-b.d,a.x-b.x,a.m-b.m,a.y-b.y⟩

variable (X : ℕ → ℝ) (a b : Weight)

def factor := (1 + X 0)^a.d * (1 + X 1)^a.x *
    (X 2 + X 3 + 1)^a.m * (1 + X 4)^a.y

theorem numeric : value X a.code = factor X a := by
  unfold code factor
  change (↑(1 : ℕ) + X 0)^a.d * (↑(1 : ℕ) + X 1)^a.x *
    (X 2 + X 3 + ↑(1 : ℕ))^a.m * (↑(1 : ℕ) + X 4)^a.y = _
  simp only [Nat.cast_one]

theorem pos (hx : ∀ n, 0 ≤ X n) : 0 < factor X a := by
  have := hx 0
  have := hx 1
  have := hx 2
  have := hx 3
  have := hx 4
  unfold factor
  positivity

theorem join : factor X (plus a b) = factor X a * factor X b := by
  simp only [plus,factor,pow_add]
  ring

theorem power (n : ℕ) : factor X (times a n) = factor X a ^ n := by
  simp only [times,factor,pow_mul,mul_pow]

theorem first : plus (meet a b) (rest a (meet a b)) = a := by
  simp only [plus,meet,rest,Nat.add_sub_of_le (min_le_left _ _)]

theorem second : plus (meet a b) (rest b (meet a b)) = b := by
  simp only [plus,meet,rest,Nat.add_sub_of_le (min_le_right _ _)]

end Weight

end
end SPR.N9.SecondBill
