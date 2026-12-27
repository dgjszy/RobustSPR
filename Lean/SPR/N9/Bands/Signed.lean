import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Strict scalar signs for the comparison polynomials

The Boolean indicates positivity. No convention for zero is built in.
-/

namespace SPR.N9.Bands

/-- A signed reading, always nonzero. -/
def Signed (s : Bool) (x : ℝ) : Prop := if s then 0 < x else x < 0

namespace Signed

variable {s t : Bool} {x y : ℝ}

theorem ne (h : Signed s x) : x ≠ 0 := by
  cases s
  · exact (show x < 0 from h).ne
  · exact (show 0 < x from h).ne'

theorem neg (h : Signed s x) : Signed (!s) (-x) := by
  cases s
  · exact neg_pos.mpr h
  · exact neg_neg_of_pos h

theorem mul (h : Signed s x) (g : Signed t y) : Signed (s == t) (x * y) := by
  cases s <;> cases t
  · exact mul_pos_of_neg_of_neg h g
  · exact mul_neg_of_neg_of_pos h g
  · exact mul_neg_of_pos_of_neg h g
  · exact mul_pos h g

theorem right (h : Signed s x) (g : 0 < y) : Signed s (x * y) := by
  cases s
  · exact mul_neg_of_neg_of_pos h g
  · exact mul_pos h g

theorem left (h : Signed s x) (g : 0 < y) : Signed s (y * x) := by
  rw [mul_comm]
  exact h.right g

theorem add (h : Signed s x) (g : Signed s y) : Signed s (x + y) := by
  cases s
  · exact add_neg h g
  · exact add_pos h g

theorem of_product (h : Signed s x) (hp : 0 < x * y) : Signed s y := by
  cases s
  · exact neg_of_mul_pos_right hp (le_of_lt h)
  · exact pos_of_mul_pos_right hp (le_of_lt h)

theorem pos_product (h : Signed s x) (g : Signed s y) : 0 < x * y := by
  cases s
  · exact mul_pos_of_neg_of_neg h g
  · exact mul_pos h g

theorem opposite (h : Signed s x) (g : Signed (!s) y) : x * y < 0 := by
  cases s
  · exact mul_neg_of_neg_of_pos h g
  · exact mul_neg_of_pos_of_neg h g

theorem of_power {k : ℕ} (h : 0 < (-1 : ℝ) ^ k * x) : Signed (k % 2 == 0) x := by
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · rw [(Nat.even_iff.mpr he).neg_one_pow,one_mul] at h
    simpa [Signed,he] using h
  · rw [(Nat.odd_iff.mpr ho).neg_one_pow,neg_one_mul,neg_pos] at h
    simpa [Signed,ho] using h

end Signed
end SPR.N9.Bands

