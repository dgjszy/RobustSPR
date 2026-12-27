import SPR.N9.Quartet.Moving

/-!
# Strict increase by ruling out every interior maximum
-/
namespace SPR.N9.Quartet
noncomputable section

open Polynomial Bands Ratio Normal Filter Topology Set

namespace Strip

variable {D : Data} (R : Strip D)

theorem cross (D : Data) (a t : ℝ) :
    tilted D a t = (D.Q false false).eval t - a * (-(D.P false).eval t * (D.W false).eval t) := by
  simp only [tilted,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
  ring

include R

theorem no_peak {m : ℝ} (hm : D.w 5 < m) (hn : m < D.z true false 2)
    (hmax : IsLocalMax (portion D) m) : False := by
  let a := (D.Q false false).eval m / (-(D.P false).eval m * (D.W false).eval m)
  have hp := R.removed hm hn.le
  have ha : 1 ≤ a := (one_le_div hp).mpr (R.saving hm.le)
  have h₀ : tilted D a m = 0 := by rw [cross,show a = _ from rfl,div_mul_cancel₀ _ hp.ne',sub_self]
  apply (ofSource R.ok R.first R.a₁ R.a₂ R.b₁ R.b₂ R.right R.last hm hn.le ha h₀ (Or.inl _)).elim
    impossible
  filter_upwards [hmax,lt_mem_nhds hm,gt_mem_nhds hn] with t ht hl hr
  have he := (div_le_div_iff₀ (R.positive ⟨hl.le,hr.le⟩) (R.positive ⟨hm.le,hn.le⟩)).mp ht
  rw [cross,sub_nonneg]
  unfold a
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [he]

/-- On the closed strip, including the true lower odd root, the fraction of
the lower sheet removed by the even width increases strictly. -/
theorem strict : StrictMonoOn (portion D) (Icc (D.w 5) (D.z true false 2)) := by
  have hz : portion D (D.w 5) = 0 := by
    simp [portion,R.ok.weak false 5 (by decide) (by decide) (by decide)]
  have pp {t : ℝ} (h : D.w 5 < t) (k : t ≤ D.z true false 2) : 0 < portion D t :=
    div_pos (R.removed h k) (R.positive ⟨h.le,k⟩)
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with h|h
  · rw [←h,hz]
    exact pp (h.trans_lt hab) hb.2
  by_contra! hx
  have hc : ContinuousOn (portion D) (Icc (D.w 5) b) :=
    (((D.P false).continuous.neg.mul (D.W false).continuous).continuousOn.div
      (D.Q false false).continuous.continuousOn
      (fun t ht => (R.positive ⟨ht.1,ht.2.trans hb.2⟩).ne'))
  obtain ⟨m,hm,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.1) hc
  have hi : portion D a ≤ portion D m := hh ⟨h.le,hab.le⟩
  have hl : D.w 5 < m := hm.1.lt_of_ne (by
    intro e
    rw [←e,hz] at hi
    exact (pp h ha.2).not_ge hi)
  rcases hm.2.eq_or_lt with e|e
  · rw [e] at hh
    apply R.no_peak h (hab.trans_le hb.2)
    filter_upwards [Icc_mem_nhds h hab] with t ht
    exact (hh ht).trans hx
  exact R.no_peak hl (e.trans_le hb.2) (hh.isLocalMax (Icc_mem_nhds hl e))

end Strip

end
end SPR.N9.Quartet
