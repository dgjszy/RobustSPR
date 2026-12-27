import SPR.General.Witness.OneAxis

/-!
# Increasing a single interval on both sides

When the larger box stays stable, one proper interior coordinate suffices
to take every failed box to one without a nonzero weak numerator. No
condition on the chosen power, on its old width or on other widths is needed.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {K J : RawBox n}

/-- Inclusion of raw boxes with strict room in at least one power. -/
def Room (K J : RawBox n) : Prop :=
  (∀ i, J.lower i ≤ K.lower i ∧ K.upper i ≤ J.upper i) ∧
  ∃ j, J.lower j < K.lower j ∧ K.upper j < J.upper j

theorem Room.mem (h : K.Room J) {a : ℝ[X]} (ha : K.Contains a) : J.Contains a := by
  exact ⟨ha.1, fun i ↦ ⟨(h.1 i).1.trans (ha.2 i).1, (ha.2 i).2.trans (h.1 i).2⟩⟩

/-- A strict inequality on just one pair of endpoints gives strict tests
against every nonzero polynomial of degree at most n on the outer box. -/
theorem Room.negative (h : K.Room J) (hj : J.Stable) (hf : ¬ K.Solved) :
    J.NegativeTests := by
  have hs : K.Stable := fun a ha ↦ hj a (h.mem ha)
  let S := Finset.univ.filter (fun i ↦ K.lower i < K.upper i)
  have hS : RawFailsAt S := ⟨K, hs, by simp [S], hf⟩
  have hn := hS.necessary.1
  intro b hb hd
  by_contra! hno
  let c := polynomial K.lower
  have hc : K.Contains c := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hweak (a) (ha : K.Contains a) := hno a (h.mem ha)
  have hd' := hd.trans (Nat.le_succ _)
  have htop := (coeff_eq_zero_of_natDegree_lt (show b.natDegree < n + 1 by omega)).symm.le
  have hstrict (a) (ha : K.Contains a) (w : ℝ) (hw : w ≠ 0) :
      0 < Segment.pairing a b w := by
    refine (hweak _ ha w).lt_of_ne fun he ↦ ?_
    obtain ⟨j, hl, hu⟩ := h.2
    apply no_axis_root hs hf (by omega) hb hd' htop hweak hw
    exact zero_of_room hj (by omega) hno (h.mem ha) j (hl.trans_le (ha.2 j).1)
      ((ha.2 j).2.trans_lt hu) hw he.symm
  obtain ⟨δ, _, hp⟩ := repair_high hd' hc hweak hstrict
  apply hf
  apply solved_of_finite hs (b := b + C δ * c)
  · exact (natDegree_add_le ..).trans (max_le hd ((natDegree_C_mul_le ..).trans hc.1.le))
  · exact fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr (hp a ha)

end SPR.General.WideBoxes.RawBox
