import SPR.N9.FreeBounds.State

/-!
# One-sided order rules with a proven fallback if a denominator reaches zero
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {a b c : ℕ} {x y z : ℝ}

theorem upper_stop (hx : x ≤ val c) (h : x * val b ≤ val a) : x ≤ val (stop a b c) := by
  unfold stop
  split
  · exact hx
  rename_i hb
  have hp := positive.mpr (Nat.pos_of_ne_zero (by simpa using hb : b ≠ 0))
  exact upper_lo hx (((le_div_iff₀ hp).mpr h).trans (div_upper a hp))

theorem safe (hx : x ≤ val c) (ha : x * y ≤ val a) (hb : val b ≤ y) (hp : 0 ≤ x) :
    x ≤ val (stop a b c) :=
  upper_stop hx ((mul_le_mul_of_nonneg_left hb hp).trans ha)

theorem gap_lower (hx : val a ≤ x) (hy : y ≤ val b) (hz : val c ≤ z)
    (ht : y / z ≤ x) :
    val (FreeCalc.small a b c) ≤ x - y / z := by
  unfold FreeCalc.small
  split
  · exact zero.le.trans (sub_nonneg.mpr ht)
  rename_i hc
  exact diff_lower hx (ratio_upper hy hz
    (positive.mpr (Nat.pos_of_ne_zero (by simpa using hc)))) ht

theorem hi_strict (ha : val a < x) (hb : val b < x) : val (hi a b) < x := by
  rw [large]
  exact max_lt ha hb
theorem lo_strict (ha : x < val a) (hb : x < val b) : x < val (lo a b) := by
  rw [Dyadic.small]
  exact lt_min ha hb

theorem bounded (hx : x ≤ 1) (hp : 0 ≤ x) (ha : x * y ≤ val a) (hb : val b ≤ y) :
    x ≤ val (cap a b) :=
  guarded hx ((mul_le_mul_of_nonneg_left hb hp).trans ha)

theorem sub_clamp (hp : 0 ≤ z) (ha : val a ≤ x) (hb : y ≤ val b) (he : x - y ≤ z) :
    val (a - b) ≤ z := clip hp ((sub_le_sub ha hb).trans he)

theorem cutU (n a : ℕ) (hn : 0 < n) : val a / n ≤ val (a / n + 1) := by
  rw [val,val,div_right_comm]
  refine div_le_div_of_nonneg_right ?_ pos.le
  push_cast
  exact Dyadic.ceil a (by exact_mod_cast hn)

theorem cap_unit (a b : ℕ) : val (cap a b) ≤ 1 := by
  unfold cap
  split
  · exact unit.le
  exact (left _ _).trans unit.le


end SPR.N9.FreeBounds
end
