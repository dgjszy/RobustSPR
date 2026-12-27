import SPR.N8.Infinity.Tests
import SPR.N8.Infinity.SmallLeft
import SPR.N8.Infinity.NegativeTest
import SPR.N8.Infinity.ThirdTest

/-!
# Reading the checked expressions in the physical chart

The four coordinates are always those of one and the same chart.
In particular evaluating the composite variable j gives the original J.
-/

namespace SPR.N8.Infinity.Tests

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

noncomputable section

/-- The four entries of the actual physical chart. -/
def input (c : Chart) : Input := ⟨c.α,c.u,c.k,c.w⟩

/-- Interpret the test syntax at the physical point. -/
def read (c : Chart) := value (input c).vec

theorem in_domain (M : Model) : Inside domain (input M.chart) := by
  let c := M.chart
  simp only [Inside,domain,input,Span.Has,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,one_mul]
  exact ⟨⟨by decide,c.α_pos.le,c.α_lt⟩,
    ⟨by decide,by have := c.u_pos; positivity,by linarith only [M.u_bound]⟩,
    ⟨by decide,c.k_pos.le,M.k_bound⟩,
    ⟨by decide,by linarith only [M.scale_lower],by linarith only [c.w_one]⟩⟩

variable (c : Chart)

@[simp] theorem add_eq (x y : Expr) : read c (x + y) = read c x + read c y := rfl
@[simp] theorem sub_eq (x y : Expr) : read c (x - y) = read c x - read c y := rfl
@[simp] theorem mul_eq (x y : Expr) : read c (x * y) = read c x * read c y := rfl
@[simp] theorem pow_eq (x : Expr) (n : ℕ) : read c (x ^ n) = read c x ^ n := rfl
theorem nat_eq (n : ℕ) : read c (OfNat.ofNat n) = (n : ℝ) := rfl
@[simp] theorem read_one : read c 1 = 1 := by simpa using nat_eq c 1
@[simp] theorem read_two : read c 2 = 2 := by simpa using nat_eq c 2
@[simp] theorem read_three : read c 3 = 3 := by simpa using nat_eq c 3
@[simp] theorem read_four : read c 4 = 4 := by simpa using nat_eq c 4
@[simp] theorem read_six : read c 6 = 6 := by simpa using nat_eq c 6
@[simp] theorem read_eight : read c 8 = 8 := by simpa using nat_eq c 8
@[simp] theorem read_twelve : read c 12 = 12 := by simpa using nat_eq c 12
@[simp] theorem a_eq : read c a = c.α := rfl
@[simp] theorem u_eq : read c u = c.u := rfl
@[simp] theorem k_eq : read c k = c.k := rfl
@[simp] theorem w_eq : read c w = c.w := rfl
@[simp] theorem j_eq : read c j = c.J := c.uw

/-- A model has a negative test in the given group. -/
def Fails (neg : Bool) (l : Label) : Prop :=
  ∃ e ∈ group neg l, read c e < 0

theorem pair {x y : Expr} :
    (∃ e ∈ [x,y], read c e < 0) ↔ read c x < 0 ∨ read c y < 0 := by simp

theorem one {x : Expr} : (∃ e ∈ [x], read c e < 0) ↔ read c x < 0 := by simp

end
end SPR.N8.Infinity.Tests
