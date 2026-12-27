import SPR.General.QuarticLift.Limit
import SPR.General.QuarticLift.Transport
import SPR.General.QuarticLift.Stable

/-!
# From a slope obstruction to a strict failure three orders up
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)}

/-- Keep every old coefficient and freeze the three new powers.
The two choices of small parameters are made in the stated order. -/
theorem transfer (hs : J.Stable) (hl : lower J < upper J) (hd : ¬ Direction J) :
    ∃ d : ℝ, 0 < d ∧ ∀ R : ℝ, ∀ hr : rate J < R, R < rate J + d →
      ∀ᶠ e : ℝ in 𝓝 0, ∀ he : 0 < e,
        let K := family J ((rate_pos J).trans hr) (scale_pos J) (sq_pos_of_pos he)
        K.Stable ∧ K.Blocks (m + 4) ∧ ¬ K.Solved := by
  have ho := isOpen_universal_compact (p := bad J (scale J))
    (isCompact_stdSimplex ℝ (Fin (m + 5))) (bad_open J (scale J))
  have h0 : ∀ x ∈ stdSimplex ℝ (Fin (m + 5)), bad J (scale J) ((rate J, 0), x) :=
    fun _ hx ↦ Classical.byContradiction fun hn ↦ hd (necessary hl hx hn)
  obtain ⟨d, hd, hu⟩ := Metric.isOpen_iff.mp ho (rate J, 0) h0
  refine ⟨d, hd, fun R hr hr' ↦ ?_⟩
  have ht : Tendsto (fun e : ℝ ↦ e ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.pow 2 : Continuous (fun e : ℝ ↦ e ^ 2)).tendsto 0
  have hsg := stable hs ((rate_pos J).trans hr) (scale_pos J) (gap J hr)
  filter_upwards [ht.eventually hsg, gt_mem_nhds hd] with e hst hed
  intro he
  have hmem : (R, e) ∈ Metric.ball (rate J, (0 : ℝ)) d := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      sub_zero, abs_of_pos he, abs_of_pos (sub_pos.mpr hr)]
    exact ⟨by linarith only [hr'], hed⟩
  have hb := blocks ((rate_pos J).trans hr) (scale_pos J) he (hu hmem)
  have hj := hst (sq_pos_of_pos he)
  exact ⟨hj, hb, hb.failed le_rfl hj⟩

theorem realization (hs : J.Stable) (hl : lower J < upper J) (hd : ¬ Direction J) :
    ∃ R e : ℝ, ∃ hr : 0 < R, ∃ he : 0 < e,
      (family J hr (scale_pos J) he).Stable ∧ ¬ (family J hr (scale_pos J) he).Solved := by
  obtain ⟨d, hp, hu⟩ := transfer hs hl hd
  obtain ⟨R, hr, hr'⟩ := exists_between (lt_add_of_pos_right (rate J) hp)
  obtain ⟨e, h, h₁⟩ := ((hu R hr hr').filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e)).exists
  exact ⟨R, e ^ 2, (rate_pos J).trans hr, sq_pos_of_pos h₁, (h h₁).1, (h h₁).2.2⟩

end
end SPR.General.QuarticLift
