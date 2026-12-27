import SPR.N9.SingleEnclosure.Bounds

/-!
# Short rules for directed arithmetic and guards
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open Dyadic SingleCalc WindowProof
variable {a b : ℕ} {x y : ℝ}

theorem rootL (hx : val a ≤ x) : val (rootD a) ≤ Real.sqrt x :=
  (root_lower _).trans (Real.sqrt_le_sqrt hx)

theorem rootH (hx : x ≤ val a) : Real.sqrt x ≤ val (rootU a) :=
  (Real.sqrt_le_sqrt hx).trans (root_upper _)

theorem sqL (hx : val a ≤ x) : val (sqD a) ≤ x^2 := by
  rw [sq]
  exact prod_lower hx hx

theorem sqH (hx : x ≤ val a) (hp : 0 ≤ x) : x^2 ≤ val (sqU a) := by
  rw [sq]
  exact prod_upper hx hx hp

theorem subL (ha : val a ≤ x) (hb : y ≤ val b) : val (a - b) ≤ max 0 (x - y) := by
  rw [sub]
  exact max_le_max le_rfl (sub_le_sub ha hb)

theorem left (a b : ℕ) : val (lo a b) ≤ val a := (small a b).trans_le (min_le_left _ _)
theorem right (a b : ℕ) : val (lo a b) ≤ val b := (small a b).trans_le (min_le_right _ _)
theorem hi_left (a b : ℕ) : val a ≤ val (hi a b) :=
  (le_max_left _ _).trans_eq (large a b).symm
theorem hi_right (a b : ℕ) : val b ≤ val (hi a b) :=
  (le_max_right _ _).trans_eq (large a b).symm

theorem below_one (hx : val a < 1) : Nat.blt a scale = true :=
  Nat.blt_eq.mpr (Dyadic.lt.mp (hx.trans_eq unit.symm))

theorem nonempty (h : 0 < val a) : Nat.blt 0 a = true :=
  Nat.blt_eq.mpr (positive.mp h)

theorem strict (ha : val a < x) (hb : x ≤ val b) : Nat.blt a b = true :=
  Nat.blt_eq.mpr (Dyadic.lt.mp (ha.trans_le hb))

theorem strict' (ha : val a ≤ x) (hb : x < val b) : Nat.blt a b = true :=
  Nat.blt_eq.mpr (Dyadic.lt.mp (ha.trans_lt hb))

theorem positive_den (ha : 0 < x) (hb : x ≤ val a) : 0 < val a := ha.trans_le hb
theorem subp (hb : val b < val a) : 0 < val (a - b) := by
  rw [sub]
  exact lt_max_of_lt_right (sub_pos.mpr hb)

theorem comp (ha : val a ≤ 1) : val (scale - a) = 1 - val a := by
  rw [sub,unit,max_eq_right (sub_nonneg.mpr ha)]

theorem div_one (ha : val a ≤ x) (hp : 0 < val a) : 1 / x ≤ val (divU scale a) :=
  ratio_upper unit.ge ha hp

theorem positive_one (ha : 1 ≤ val a) : 0 < val a := one_pos.trans_le ha

end SPR.N9.SingleEnclosure
end
