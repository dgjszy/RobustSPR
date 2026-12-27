import SPR.N8.Bounds445.Clamp

/-!
# Locating the exact minimizer to within one integer unit
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic


/-- Every occurrence of the clamped minimizer uses the same real point. -/
structure Approx (a : ℕ) (x : ℝ) : Prop where
  le : val a ≤ x
  ge : x ≤ val (a + 1)

namespace Approx

variable {a b : ℕ} {x y : ℝ}

theorem product (a b : ℕ) : Approx (down a b) (val a * val b) :=
  ⟨floor_prod _ _, ceil_prod _ _⟩

theorem low (h : Approx a x) (k : Approx b y) : Approx (min a b) (min x y) := by
  refine ⟨le_min ((vle.mpr (min_le_left _ _)).trans h.le)
    ((vle.mpr (min_le_right _ _)).trans k.le), ?_⟩
  rcases le_total a b with he|he
  · rw [min_eq_left he]
    exact (min_le_left _ _).trans h.ge
  · rw [min_eq_right he]
    exact (min_le_right _ _).trans k.ge

theorem high (h : Approx a x) (k : Approx b y) : Approx (max a b) (max x y) := by
  refine ⟨?_, max_le (h.ge.trans (vle.mpr (Nat.add_le_add_right (le_max_left _ _) 1)))
    (k.ge.trans (vle.mpr (Nat.add_le_add_right (le_max_right _ _) 1)))⟩
  rcases le_total a b with he|he
  · rw [max_eq_right he]
    exact k.le.trans (le_max_right _ _)
  · rw [max_eq_left he]
    exact h.le.trans (le_max_left _ _)

theorem critical (a : ℕ) (ha : unit ≤ 4 * a) :
    Approx ((4 * a - unit) / 3) ((4 * val a - 1) / 3) := by
  have hl := vle.mpr (Nat.mul_div_le (4 * a - unit) 3)
  have hu := vle.mpr (Nat.lt_mul_div_succ (4 * a - unit) (by decide : 0 < 3)).le
  rw [vsub ha, vmul, vmul, vone] at hl hu
  push_cast at hl hu
  constructor <;> linarith only [hl, hu]

theorem clamp (b : Cell) (p : ℕ) :
    Approx (b.minimizer p) (pivot (val p * val b.t) (val p * val b.T) (val b.J)) := by
  rcases le_total unit (4 * b.J) with h|h
  · exact (product p b.t).high ((product p b.T).low (critical _ h))
  have hh : 4 * val b.J ≤ 1 := by
    have hx := vle.mpr h
    simpa using hx
  have he : min (val p * val b.T) ((4 * val b.J - 1) / 3) ≤ val p * val b.t :=
    (min_le_right _ _).trans ((show (4 * val b.J - 1) / 3 ≤ 0 by linarith only [hh]).trans
      (mul_nonneg (nn _) (nn _)))
  rw [Cell.minimizer, pivot, max_eq_left he, Nat.sub_eq_zero_of_le h]
  simpa using product p b.t

end Approx

end
end SPR.N8.Bounds445
