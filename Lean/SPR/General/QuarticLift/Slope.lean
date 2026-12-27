import SPR.General.QuarticLift.Reciprocal
import SPR.General.QuarticLift.Parameters

/-!
# Endpoint inequalities at infinity for the original box
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)}

/-- The upper slope follows from a physical test on one admissible member. -/
theorem upper_slope (hd : b.natDegree ≤ m + 2)
    (hw : ∀ a, J.Contains a → ∀ w, 0 ≤ Segment.pairing a b w) :
    scale J * upper J * b.coeff (m + 2) ≤ b.coeff (m + 1) := by
  obtain ⟨v, hv, ht, hp⟩ := endpoint J (Or.inl rfl)
  let y : RowSpace (m + 2) := fun i ↦ b.coeff i
  have he : polynomial y = b := numeratorPoly_eq_of_degree hd
  have h := tail_nonneg y v (he.symm ▸ hw _ (member hv))
  rw [ht, hp, ← scale_eq J] at h
  change b.coeff (m + 2) * (scale J * lower J * upper J) ≤ b.coeff (m + 1) * lower J at h
  apply le_of_mul_le_mul_right _ (lower_pos J)
  linarith only [h]

/-- A strictly favorable leading pair controls the entire tail uniformly. -/
theorem tail_pos (hd : b.natDegree ≤ m + 2) (hb : 0 < b.coeff (m + 2))
    (hz : scale J * upper J * b.coeff (m + 2) < b.coeff (m + 1)) :
    ∃ r : ℝ, ∀ a, J.Contains a → ∀ w : ℝ, r < |w| → 0 < Segment.pairing a b w := by
  let y : RowSpace (m + 2) := fun i ↦ b.coeff i
  have he : polynomial y = b := numeratorPoly_eq_of_degree hd
  have ho : IsOpen {z : ℂ | ∀ v ∈ Icc J.lower J.upper, 0 < reverseTest y v z} :=
    isOpen_universal_compact isCompact_Icc (isOpen_lt continuous_const (reverse_continuous y))
  have h0 : (0 : ℂ) ∈ {z : ℂ | ∀ v ∈ Icc J.lower J.upper, 0 < reverseTest y v z} := by
    intro v hv
    rw [reverse_zero, sub_pos]
    have ht : lower J ≤ top v := hv.1 _
    have hp : top (rest v) ≤ prev J := hv.2 _
    have h := mul_lt_mul_of_pos_right hz (lower_pos J)
    have hz' := (mul_pos (mul_pos (scale_pos J) (upper_pos J)) hb).trans hz
    rw [← scale_eq J] at hp
    change b.coeff (m + 2) * top (rest v) < b.coeff (m + 1) * top v
    linarith only [h, mul_le_mul_of_nonneg_left hp hb.le, mul_le_mul_of_nonneg_left ht hz'.le]
  obtain ⟨d, hd, hh⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨d⁻¹, fun a ha w hw ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := as_row ha
  have hp := (inv_pos.mpr hd).trans hw
  have hn := abs_pos.mp hp
  have hi : (axis w)⁻¹ ∈ Metric.ball (0 : ℂ) d := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    simpa [axis] using (inv_lt_comm₀ hp hd).mpr hw
  rw [← he, reverse_eq y v hn]
  exact mul_pos (hh hi v hv) (Complex.normSq_pos.mpr (pow_ne_zero _ (axis_ne_zero hn)))

end
end SPR.General.QuarticLift
