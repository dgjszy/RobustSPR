import SPR.General.Witness.Faces
import SPR.General.Witness.Robust

/-!
# Any proper stable enlargement removes all weak directions

A contact on the inner box must use one fixed parity face. A strict
solution on that face supplies a single perturbation that is positive
on every zero of the weak numerator, including zero and infinity.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} {J K : RawBox n}

/-- Even one endpoint of one interval is enough. The remaining
intervals may be unchanged, and the widened one may have been frozen. -/
theorem Proper.negative (h : K.Proper J) (hj : J.Stable) (hf : ¬ K.Solved) :
    J.NegativeTests := by
  have hs : K.Stable := fun a ha ↦ hj a (h.mem ha)
  let S := Finset.univ.filter (fun i ↦ K.lower i < K.upper i)
  have hS : RawFailsAt S := ⟨K, hs, by simp [S], hf⟩
  have hn := hS.necessary.1
  intro b hb hd
  by_contra! hno
  have hweak (a) (ha : K.Contains a) := hno a (h.mem ha)
  have htop := (coeff_eq_zero_of_natDegree_lt (show b.natDegree < n + 1 by omega)).symm.le
  have hroot (w : ℝ) (hw : w ≠ 0) :=
    no_axis_root hs hf (by omega) hb (hd.trans (Nat.le_succ _)) htop hweak hw
  obtain ⟨c, hc, _, ⟨h₀, h₁⟩, hcontact⟩ := h.contact_solution hj (by omega) hno hroot
  have hnn := Witness.weak_coefficients hs hd hweak
  let v : RowSpace n := fun j ↦ b.coeff j
  let d : RowSpace n := fun j ↦ c.coeff j
  have hv : numeratorPoly v = b := numeratorPoly_eq_of_degree hd
  have hd' : numeratorPoly d = c := numeratorPoly_eq_of_degree hc.le
  have hh (r : RowSpace n) (hr : r ∈ K.rows) :
      0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d) := by
    obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩ := hr
    change x ∈ Icc (0 : ℝ) 1 at hx
    let a := numeratorPoly q
    have ha : K.Contains a := K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
    change 0 ≤ rowDot (compactRow a x) v ∧
      (rowDot (compactRow a x) v = 0 → 0 < rowDot (compactRow a x) d)
    rcases eq_or_lt_of_le hx.1 with hₓ | hₓ
    · rw [← hₓ, rowDot_compactRow_zero, rowDot_compactRow_zero]
      exact ⟨mul_nonneg (hnn 0) (K.coeff_pos ha 0).le,
        fun _ ↦ mul_pos h₀ (K.coeff_pos ha 0)⟩
    rcases lt_or_eq_of_le hx.2 with h' | h'
    · obtain ⟨w, hw, rfl⟩ := Loss.physical_point ⟨hₓ, h'⟩
      rw [rowDot_at_frequency ha.1.le, rowDot_at_frequency ha.1.le, hv, hd']
      have ht : 0 < (1+w^2)^n := by positivity
      refine ⟨div_nonneg (hweak _ ha w) ht.le, fun he ↦ div_pos ?_ ht⟩
      exact hcontact a ha w (sq_pos_iff.mp hw) ((div_eq_zero_iff.mp he).resolve_right ht.ne')
    · rw [h', rowDot_compactRow_one ha.1.le, rowDot_compactRow_one ha.1.le]
      exact ⟨mul_nonneg (hnn n) (K.coeff_pos ha (Fin.last n)).le,
        fun _ ↦ mul_pos h₁ (K.coeff_pos ha (Fin.last n))⟩
  obtain ⟨_, _, ht⟩ := K.correction v d hh
  exact hf ⟨_, K.solution_of_rows hs _ ht⟩

/-- This conclusion also applies to slices at a single extreme endpoint. -/
theorem Proper.inner_solved (h : K.Proper J) (hj : J.Stable) (hw : ¬ J.NegativeTests) :
    K.Solved := by
  by_contra hf
  exact hw (h.negative hj hf)

end SPR.General.WideBoxes.RawBox
