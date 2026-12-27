import SPR.N9.Width115.Chord

/-!
# Simultaneous two-root estimates even at a repeated evaluation node
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open Polynomial SPR.N8
variable (D : Axis)

open Filter Set Topology

theorem account_all (t : ℝ) : D.surplus t = D.allowance t := by
  have he : D.surplus =ᶠ[𝓝[>] t] D.allowance := by
    have avoid (v : ℝ) : ∀ᶠ u in 𝓝[>] t, u ≠ v := by
      rcases lt_or_ge t v with hv|hv
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)] with u hu
        exact (show u < v from hu).ne
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hv.trans_lt (show t < u from hu)).ne'
    filter_upwards [avoid D.α,avoid D.i] with u ha hi
    exact D.account ha hi
  have hl : Continuous D.surplus := by unfold surplus; fun_prop
  have hr : Continuous D.allowance := by unfold allowance; fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq
    (hl.continuousWithinAt (s := Ioi t)) (hr.continuousWithinAt (s := Ioi t)) he

theorem paid {t : ℝ} (ht : 0 ≤ t) :
    D.p*((D.k-t)*(D.n-t)) + D.g*D.rest ≤ D.g*((D.γ-t-D.gap)*(D.δ-t)) := by
  have he := D.allowance_nonneg ht
  rw [← D.account_all t,surplus] at he
  linarith only [he]

theorem strict {t : ℝ} (ht : 0 ≤ t) :
    D.p*((D.k-t)*(D.n-t)) < D.g*((D.γ-t-D.gap)*(D.δ-t)) :=
  (lt_add_of_pos_right _ (mul_pos D.gp D.rest_pos)).trans_le (D.paid ht)

theorem room : D.k+D.gap < D.γ := by
  have he := D.strict (D.ap.trans (D.ai.trans D.ik)).le
  rw [sub_self,zero_mul,mul_zero] at he
  have hp := pos_of_mul_pos_left (pos_of_mul_pos_right he D.gp.le)
    (sub_pos.mpr (D.kg.trans D.gd)).le
  linarith only [hp]

end
end SPR.N9.Width115.Axis
