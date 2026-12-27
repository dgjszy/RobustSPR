import SPR.N8.Obstruction.Rows
import SPR.N8.Inversion.Synthesis
import SPR.N8.Obstruction.Widths

/-!
# Extraction of the alternating real equations from the octic failure reduction

Take the actual positive-frequency positions and corners. On a repeated
positive branch every layer supplies such data with the same two cuts.
No assumption that the initial box had that word is used.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8}

namespace Witness

variable (W : Witness K)

/-- The height signs follow the chosen physical orientation, also at a single end. -/
theorem chart_height (i : Fin W.chart.rows) :
    Signed (!W.chart.up i) (W.rows.height (W.chart.rowIndex i)) := by
  have h := W.actual.up_iff i
  have hp := (W.rows.physical _ (W.actual.mem i)).2.2.1
  have hn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp.ne').2).2
  cases hu : W.chart.up i
  · exact lt_of_le_of_ne (not_lt.mp fun he ↦ Bool.false_ne_true (hu.symm.trans (h.mpr he))) hn
  · exact h.mp hu

/-- Extract the physical readings with their prescribed corner at every index. -/
def alternating : AlternatingRows K W.poly W.chart W.left W.right where
  x i := (W.rows.frequency (W.chart.rowIndex i))^2
  h i := W.rows.height (W.chart.rowIndex i)
  pos i := sq_pos_of_pos (W.rows.physical _ (W.actual.mem i)).1
  ordered i j hij := W.rows.ordered _ (W.actual.mem i) _ (W.actual.mem j)
    (W.chart.rowIndex_strictMono hij)
  sign := W.chart_height
  even i := by
    have he := (W.rows.corner_axes W.stable W.failed W.cert (W.actual.mem i)).2.2.2.1
    rw [W.actual.corner W.stable W.failed W.cert,evenAxis_parityCorner] at he
    exact he
  odd i := by
    have ho := (W.rows.corner_axes W.stable W.failed W.cert (W.actual.mem i)).2.2.2.2
    rw [W.actual.corner W.stable W.failed W.cert,oddAxis_parityCorner] at ho
    exact ho

end Witness

/-- Only these three charts occur in the residual test. The positive list
applies to a layer of a repeated sequence. -/
def Residual (K : Box 8) (k : PhaseChart) (p q : ℕ) : Prop :=
  (k = .negative ∧ (p,q) ∈ negativeCuts) ∨
  (k = .infinity ∧ K.lower 0 < K.upper 0 ∧ (p,q) ∈ infinityCuts) ∨
  (k = .positive ∧ (p,q) ∈ repeatedCuts)

/-- For existence of some failed box the repeated cases can be read
on a single strict layer. This loses the additional limit information. -/
theorem residual_witness (hf : ¬ P 8) :
    ∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ W : Witness K, Residual K W.chart W.left W.right := by
  rcases full_failure_reduction hf with ⟨J,hw,W,h⟩ | ⟨J,hw,u,h⟩
  · refine ⟨J,hw,W,?_⟩
    rcases h.cuts with hn | ⟨he,hi⟩
    · exact Or.inl hn
    · exact Or.inr (Or.inl ⟨he,W.constant_active he,hi⟩)
  · refine ⟨_,(u.s 0).full hw,(u.s 0).witness,Or.inr (Or.inr ⟨u.chart 0,?_⟩)⟩
    change (u.s 0).witness.cuts ∈ repeatedCuts
    rw [u.repeated]
    exact h.cuts

end
end SPR.N8
