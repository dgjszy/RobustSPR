import SPR.N8.Bounds445.Tree
import SPR.N8.Dyadic.Root
import SPR.N8.Dyadic.Interval

/-!
# Rounding lemmas for capped ratios and truncated cubic tests
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic


variable {x y : ℝ} {a b c : ℕ}

/-- Use the known upper bound when the interval still contains zero. -/
theorem bound_hi (h : Hi a x) (k : Lo b y) (ht : Hi c (x / y)) : Hi (bound a b c) (x / y) := by
  unfold bound
  split
  · exact ht
  · rename_i hn
    have hp : 0 < b := Nat.pos_of_ne_zero (by simpa using hn)
    exact ht.best (h.div k hp)

/-- The trial denominator is used on both sides of the product. -/
theorem cube_le (a : ℕ) : val (cube a) ^ 3 ≤ val a := by
  let t := trial a
  have hh : val (cube a) ≤ val t := vle.mpr
    ((min_le_right _ _).trans (min_le_left _ _))
  have hq : val (cube a) ≤ val (quot a (high t t)) := vle.mpr
    ((min_le_right _ _).trans (min_le_right _ _))
  have hu := (mul_le_mul hh hh (nn _) ((nn _).trans hh)).trans (ceil_prod _ _)
  rw [pow_succ, sq, mul_comm]
  exact (mul_le_mul hq hu (mul_nonneg (nn _) (nn _)) (nn _)).trans (floor_div _ _)

theorem cube_one (a : ℕ) : val (cube a) ≤ 1 := by
  unfold cube
  exact (vle.mpr (min_le_left _ _)).trans_eq vone

theorem deficit_hi (a : ℕ) : Hi (deficit a) ((1 - val (cube a)) ^ 3) := by
  have hh := (Lo.self (cube a)).comp (cube_one a)
  rw [pow_succ]
  exact hh.square.mul hh

end
end SPR.N8.Bounds445
