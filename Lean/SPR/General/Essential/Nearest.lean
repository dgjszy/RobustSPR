import SPR.General.FirstLoss

/-!
# A supporting ball in coefficient space

An open set of good translations contains a ray up to the boundary at zero.
In any prescribed neighborhood of zero find a bad center where every
direction in one open half space leads to good translations.
-/

namespace SPR.General.Essential

open Set Filter
open scoped Topology

noncomputable section

variable {n : ℕ}

private def cost (u v : RowSpace n) : ℝ := ∑ i, (v i - u i)^2

private theorem coordinate (u v : RowSpace n) (i) : (v i - u i)^2 ≤ cost u v :=
  Finset.single_le_sum (f := fun i ↦ (v i - u i)^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

private theorem close {r : ℝ} (hr : 0 < r) (u v : RowSpace n)
    (h : cost u 0 < (r / 2) ^ 2) (hv : cost u v ≤ cost u 0) :
    v ∈ Metric.ball (0 : RowSpace n) r := by
  apply (dist_pi_lt_iff hr).mpr
  intro i
  have hu := (coordinate u 0 i).trans_lt h
  have hw := (coordinate u v i).trans_lt (hv.trans_lt h)
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hu ⊢
  have ha : -(r/2) < v i - u i ∧ v i - u i < r/2 := by
    simpa only [abs_lt] using (sq_lt_sq.mp hw).trans_eq (abs_of_pos (half_pos hr))
  have hb := abs_lt.mp ((sq_lt_sq.mp hu).trans_eq (abs_of_pos (half_pos hr)))
  rw [abs_lt]
  constructor <;> linarith

private theorem expansion (u v d : RowSpace n) (t : ℝ) :
    cost u (v + t • d) = cost u v + t * (2 * rowFunctional (v - u) d + t * cost 0 d) := by
  simp only [cost, rowFunctional_apply, rowDot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

/-- No smoothness or convexity of the feasible set is needed. -/
theorem nearest {s U : Set (RowSpace n)} (ho : IsOpen s) (hz : 0 ∉ s)
    (u : RowSpace n) (hp : ∀ t : ℝ, 0 < t → t • u ∈ s) (hu : IsOpen U) (h0 : 0 ∈ U) :
    ∃ v ∈ U, v ∉ s ∧ ∃ N : RowSpace n →ₗ[ℝ] ℝ, (∃ d, N d < 0) ∧
      ∀ d, N d < 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, v + t • d ∈ s := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hu 0 h0
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, cost (t • u) 0 < (r / 2)^2 := by
    have hc : Continuous (fun t : ℝ ↦ cost (t • u) 0) := by
      simp only [cost, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact hc.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (show cost ((0 : ℝ) • u) 0 < (r/2)^2 by
        simpa [cost] using (show (0 : ℝ) < (r/2)^2 by positivity)))
  obtain ⟨a, ha, he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ht).exists
  let w := a • u
  have hw : w ∈ s := hp _ ha
  let F := Metric.closedBall (0 : RowSpace n) r ∩ sᶜ
  have hc : IsCompact F := (isCompact_closedBall _ _).inter_right ho.isClosed_compl
  have hm : (0 : RowSpace n) ∈ F := ⟨Metric.mem_closedBall_self hr.le, hz⟩
  have hf : Continuous (cost w) := by unfold cost; fun_prop
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn ⟨0, hm⟩ hf.continuousOn
  have hle : cost w v ≤ cost w 0 := hmin hm
  have hnear := close hr w v he hle
  let N := rowFunctional (v - w)
  have hn : N (w - v) < 0 := by
    have hne : w ≠ v := fun h ↦ hv.2 (h ▸ hw)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine Finset.sum_neg' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (w j - v j)]
    · simp only [Pi.sub_apply]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
  refine ⟨v, hb hnear, hv.2, N, ⟨_, hn⟩, fun d hd ↦ ?_⟩
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * N d + t * cost 0 d < 0 := by
    have hc' : Continuous (fun t : ℝ ↦ 2 * N d + t * cost 0 d) := by fun_prop
    exact hc'.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (show 2 * N d + 0 * cost 0 d < 0 by linarith))
  filter_upwards [ht', self_mem_nhdsWithin] with t ht' hpos
  have hlt : cost w (v + t • d) < cost w v := by
    rw [expansion]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hpos ht')
  by_contra hbad
  exact hlt.not_ge (hmin ⟨Metric.ball_subset_closedBall (close hr w _ he (hlt.le.trans hle)),
    hbad⟩)

end

end SPR.General.Essential
