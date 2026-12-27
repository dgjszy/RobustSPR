import SPR.General.TwoMembers.Segment
import SPR.General.Lift.Exterior
import SPR.General.Marginals.Strict

/-!
# Two arbitrary members admit a common strict numerator of degree n - 1

This also covers a constant segment and coincident rays. A stable outer
box permits the introduction of one distinct ray by varying only the
constant of a representative. The original two members are unchanged.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Segment

variable {n : ℕ} {K : RawBox n} {p q : ℝ[X]}

private theorem single (hn : 1 ≤ n) (hs : K.Stable) (hp : K.Projective p) :
    ∃ b : ℝ[X], b.natDegree + 1 = n ∧ FrequencySPR p b := by
  obtain ⟨J, hj, hroom⟩ := K.outer hs
  obtain ⟨hm, hd, r, hr, ha⟩ := (K.projective_iff p).mp hp
  let a := C r * p
  have hja : J.Contains a := ⟨ha.1, fun i ↦ ⟨(hroom i).1.le.trans (ha.2 i).1,
    (ha.2 i).2.trans (hroom i).2.le⟩⟩
  have hjp := (J.projective_iff p).mpr ⟨hm, hd, r, hr, hja⟩
  let v (i : Fin (n + 1)) := if i = 0 then J.lower 0 else a.coeff i
  have hv : J.Contains (polynomial v) := by
    apply J.contains_polynomial
    intro i
    by_cases hi : i = 0
    · subst i
      exact ⟨le_rfl, J.ordered 0⟩
    · simpa only [v, if_neg hi] using hja.2 i
  obtain ⟨q, hq, s, _, he⟩ := J.projective_of_contains hv
  have hne : p ≠ q := by
    rintro rfl
    have ht : Fin.last n ≠ 0 := by
      intro h
      have h' := congrArg Fin.val h
      simp at h'
      omega
    have hl : p.coeff (Fin.last n) = 1 := by
      simpa only [Fin.val_last, hd] using hm.coeff_natDegree
    have h := polynomial_coeff (n := n) v (Fin.last n)
    rw [he, coeff_C_mul, hl, mul_one, show v (Fin.last n) = a.coeff (Fin.last n) by
      simp [v, ht]] at h
    simp only [a, coeff_C_mul, hl, mul_one] at h
    have hz := polynomial_coeff (n := n) v 0
    rw [he, h] at hz
    exact ((hroom 0).1.trans_le (ha.2 0).1).ne hz.symm
  obtain ⟨b, hb, h, _⟩ := distinct_pair hn hj hjp hq hne
  exact ⟨b, hb, h⟩

/-- A common strict proper numerator for any pair of members, allowing coincidence. -/
theorem proper_pair (hn : 1 ≤ n) (hs : K.Stable) {a d : ℝ[X]}
    (ha : K.Contains a) (hd : K.Contains d) :
    ∃ b : ℝ[X], b.natDegree + 1 = n ∧
      (∀ w, 0 < pairing a b w) ∧ ∀ w, 0 < pairing d b w := by
  obtain ⟨p, hp, r, hr, rfl⟩ := K.projective_of_contains ha
  obtain ⟨q, hq, s, hs', rfl⟩ := K.projective_of_contains hd
  have h : ∃ b : ℝ[X], b.natDegree + 1 = n ∧ FrequencySPR p b ∧ FrequencySPR q b := by
    rcases eq_or_ne p q with rfl | he
    · obtain ⟨b, hb, hf⟩ := single hn hs hp
      exact ⟨b, hb, hf, hf⟩
    · exact distinct_pair hn hs hp hq he
  obtain ⟨b, hb, h₀, h₁⟩ := h
  refine ⟨b, hb, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [pairing_scale]
    exact mul_pos hr ((frequencySPR_iff_pairing_pos (K.stable_iff_projective.mp hs p hp)).mp h₀ w)
  · rw [pairing_scale]
    exact mul_pos hs' ((frequencySPR_iff_pairing_pos (K.stable_iff_projective.mp hs q hq)).mp h₁ w)

end SPR.General.WideBoxes.RawBox
