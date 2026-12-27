import SPR.General.QuarticLift.Matching

/-!
# Correct a strict interior direction at zero and in the tail
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)}

/-- Positive near both ends of the real frequency axis. -/
def Friendly (J : RawBox (m + 1)) (f : ℝ[X]) : Prop :=
  ∃ r : ℝ, ∀ a, J.Contains a → ∀ w : ℝ, (w = 0 ∨ r < |w|) → 0 < Segment.pairing a f w

/-- On the remaining compact interval a single small perturbation is enough. -/
theorem adjust (f : ℝ[X]) (hf : Friendly J f)
    (hw : ∀ a, J.Contains a → ∀ w, 0 ≤ Segment.pairing a b w)
    (hs : ∀ a, J.Contains a → ∀ w, w ≠ 0 → 0 < Segment.pairing a b w) :
    ∃ d : ℝ, 0 < d ∧ ∀ a, J.Contains a → ∀ w,
      0 < Segment.pairing a (b + C d * f) w := by
  obtain ⟨r, hr⟩ := hf
  let A (g : ℝ[X]) (x : RowSpace (m + 1) × ℝ) := Segment.pairing (polynomial x.1) g x.2
  have hc (g : ℝ[X]) : Continuous (A g) := by
    have ha : Continuous (fun x : RowSpace (m + 1) × ℝ ↦
        Segment.value (polynomial x.1) (axis x.2)) :=
      value_continuous.comp (show Continuous (fun x : RowSpace (m + 1) × ℝ ↦ (x.1, axis x.2))
        by unfold axis; fun_prop)
    have hg : Continuous (fun x : RowSpace (m + 1) × ℝ ↦ Segment.value g (axis x.2)) := by
      simp only [Segment.value, ← eval_map]
      exact (g.map (algebraMap ℝ ℂ)).continuous.comp (by unfold axis; fun_prop)
    exact Complex.continuous_re.comp (hg.mul ha.star)
  let D := (Icc J.lower J.upper ×ˢ Icc (-r) r) ∩ {x | A f x ≤ 0}
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (hc f) continuous_const)
  have ho : IsOpen {e : ℝ | ∀ x ∈ D, 0 < A b x + e * A f x} :=
    isOpen_universal_compact hD (isOpen_lt continuous_const
      (((hc b).comp continuous_snd).add (continuous_fst.mul ((hc f).comp continuous_snd))))
  have h0 : (0 : ℝ) ∈ {e : ℝ | ∀ x ∈ D, 0 < A b x + e * A f x} := by
    rintro ⟨v, w⟩ ⟨⟨hv, _⟩, hg⟩
    have hp := member hv
    have hn : w ≠ 0 := fun he ↦ not_lt_of_ge hg (hr _ hp w (.inl he))
    simpa [A] using hs _ hp w hn
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  obtain ⟨e, he, he'⟩ := exists_between hd
  refine ⟨e, he, fun a ha w ↦ ?_⟩
  have eq : Segment.pairing a (b + C e * f) w =
      Segment.pairing a b w + e * Segment.pairing a f w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  rw [eq]
  rcases lt_or_ge 0 (Segment.pairing a f w) with h|h
  · exact add_pos_of_nonneg_of_pos (hw _ ha w) (mul_pos he h)
  have hl : |w| ≤ r := le_of_not_gt fun ht ↦ h.not_gt (hr a ha w (.inr ht))
  obtain ⟨v, hv, rfl⟩ := as_row ha
  exact hball (show e ∈ Metric.ball (0 : ℝ) d by simpa [Real.dist_eq, abs_of_pos he] using he')
    (v, w) ⟨⟨hv, abs_le.mp hl⟩, h⟩

end
end SPR.General.QuarticLift
