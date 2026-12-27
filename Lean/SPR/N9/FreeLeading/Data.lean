import SPR.General.WideBoxes.Definitions
import SPR.General.Loss.Interlacing

/-!
# A ninth-order family with six prescribed moving coordinates

The ten entries follow ascending powers. The intervals at indices 2, 3, 6, 7
can independently stay fixed or open by one unit on either side. Stability
will be proved on the largest box, and failure on the smallest one.
-/

namespace SPR.N9.FreeLeading

open Polynomial General General.WideBoxes General.RadiusBound

noncomputable section

/-- Positions of the six essential intervals of this construction. -/
def seed : Finset (Fin 10) := {0, 1, 4, 5, 8, 9}

/-- Lower endpoints of the small box, in integer units. -/
def lo : Fin 10 → ℝ :=
  ![10, 2015010, 156000000000, 2016000000000, 1000000000000000,
    1000000000000000, 2016000000000, 156000000000, 2015010, 10]

/-- Upper endpoints of the small box, with the same reversal symmetry. -/
def hi : Fin 10 → ℝ :=
  ![143990, 22463990, 156000000000, 2016000000000, 12000000000000000,
    12000000000000000, 2016000000000, 156000000000, 22463990, 143990]

private theorem endpoints (i : Fin 10) :
    1 < lo i ∧ lo i ≤ hi i ∧ (lo i < hi i ↔ i ∈ seed) := by
  fin_cases i <;> norm_num [lo, hi, seed] <;> decide

/-- Select additional coordinates to open. No constraint links any two coefficients. -/
def pad (S : Finset (Fin 10)) (i : Fin 10) : ℝ := if i ∈ S then 1 else 0

private theorem pad_bounds (S : Finset (Fin 10)) (i : Fin 10) :
    0 ≤ pad S i ∧ pad S i ≤ 1 := by
  unfold pad
  split <;> norm_num

/-- Even if the endpoint lists read the same in reverse, members need not be reciprocal. -/
def box (S : Finset (Fin 10)) : RawBox 9 where
  lower i := lo i - pad S i
  upper i := hi i + pad S i
  positive i := sub_pos.mpr ((pad_bounds S i).2.trans_lt (endpoints i).1)
  ordered i := (sub_le_self _ (pad_bounds S i).1).trans
    ((endpoints i).2.1.trans (le_add_of_nonneg_right (pad_bounds S i).1))

/-- Exact support, including the possibly moving leading coefficient. -/
theorem support (S : Finset (Fin 10)) (i : Fin 10) :
    (box S).lower i < (box S).upper i ↔ i ∈ seed ∪ S := by
  change lo i - pad S i < hi i + pad S i ↔ _
  rw [Finset.mem_union, ← (endpoints i).2.2]
  by_cases h : i ∈ S
  · simp [pad, h]
    linarith [(endpoints i).2.1]
  · simp [pad, h]

theorem outer_bounds {S : Finset (Fin 10)} {a : ℝ[X]} (ha : (box S).Contains a)
    (i : Fin 10) : lo i - 1 ≤ a.coeff i ∧ a.coeff i ≤ hi i + 1 := by
  have h := ha.2 i
  exact ⟨(sub_le_sub_left (pad_bounds S i).2 _).trans h.1,
    h.2.trans (add_le_add_right (pad_bounds S i).2 _)⟩

theorem inner {S : Finset (Fin 10)} {c : Fin 10 → ℝ}
    (hc : ∀ i, lo i ≤ c i ∧ c i ≤ hi i) : (box S).Contains (polynomial c) := by
  apply RawBox.contains_polynomial
  intro i
  exact ⟨(sub_le_self _ (pad_bounds S i).1).trans (hc i).1,
    (hc i).2.trans (le_add_of_nonneg_right (pad_bounds S i).1)⟩

/-- Axis evaluation after removing the odd frequency factor, if present. -/
def axis (c : Fin 10 → ℝ) (t : ℝ) (odd : Bool) : ℝ :=
  if odd then c 1 - c 3 * t + c 5 * t^2 - c 7 * t^3 + c 9 * t^4
  else c 0 - c 2 * t + c 4 * t^2 - c 6 * t^3 + c 8 * t^4

/-- The physical coefficient vector, with its true leading term. -/
def vec (a : ℝ[X]) (j : Fin 10) : ℝ := a.coeff j

theorem eval_even {a : ℝ[X]} (ha : a.natDegree ≤ 9) (t : ℝ) :
    (evenAxis a).eval t = axis (vec a) t false := by
  have hd : (evenAxis a).natDegree < 5 := Nat.lt_succ_of_le (evenAxis_degree_le ha)
  rw [eval_eq_sum_range' hd]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, axis, vec]
  ring

theorem eval_odd {a : ℝ[X]} (ha : a.natDegree ≤ 9) (t : ℝ) :
    (oddAxis a).eval t = axis (vec a) t true := by
  have hd : (oddAxis a).natDegree < 5 := Nat.lt_succ_of_le (oddAxis_degree_le ha)
  rw [eval_eq_sum_range' hd]
  norm_num [Finset.sum_range_succ, coeff_oddAxis, axis, vec]
  ring

end
end SPR.N9.FreeLeading
