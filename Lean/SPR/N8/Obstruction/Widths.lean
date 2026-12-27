import SPR.N8.RemainingLists
import SPR.General.StableBoxes

/-!
# Keeping all eight widths positive in an existence proof

Enlarge a putative failing box before first loss. Its midpoint contraction
has all widths positive. A right translation preserves each positive
coefficient of the parity widths, including after scaling the upper even
side by any positive fraction. Thus one may select full-width *witnesses*
even though the original synthesis problem allows arbitrary degeneracies.
-/

namespace SPR.N8

open Polynomial SPR.General

noncomputable section

variable {K : Box 8}

/-- Begin with a failed box that may have singleton coordinates. -/
theorem full_witness (hf : ¬ P 8) :
    ∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ Nonempty (Witness K) := by
  obtain ⟨J,hs,hj,_⟩ := firstLoss hf
  obtain ⟨L,hl,hw,hsub⟩ := J.exists_rational_outer hs
  have hn : ¬ L.HasSPR := by
    rintro ⟨b,hb,h⟩
    apply hj
    refine ⟨b,hb,fun a ha ↦ h a ⟨ha.1,ha.2.1,fun j ↦ ?_⟩⟩
    exact ⟨(hsub j).1.le.trans (ha.2.2 j).1,(ha.2.2 j).2.trans (hsub j).2.le⟩
  obtain ⟨r,hr,hu,hf',⟨D⟩⟩ := L.first_loss_has_contactCertificate hl hn
  refine ⟨_,?_,Witness.of_certificate (L.contract_stable hl hr.le hu) hf' D⟩
  intro j
  apply sub_pos.mp
  rw [L.contract_width]
  exact mul_pos hr (sub_pos.mpr (hw j).1)

private theorem taylor_positive {c : ℝ} (hc : 0 ≤ c) {p : ℝ[X]}
    (hn : ∀ i, 0 ≤ p.coeff i) {j : ℕ} (hj : 0 < p.coeff j) :
    0 < (taylor c p).coeff j := by
  rw [taylor_coeff,eval_eq_sum_range]
  apply Finset.sum_pos' _ ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),?_⟩
  · intro i _
    rw [hasseDeriv_coeff]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn _)) (pow_nonneg hc _)
  · simpa [hasseDeriv_coeff] using hj

private theorem width_as_axis (K : Box 8) (j : Fin 8) :
    width K j = if j.val % 2 = 0 then (evenWidth K).coeff (j.val/2)
      else (oddWidth K).coeff (j.val/2) := by
  fin_cases j <;> norm_num [evenWidth,oddWidth,coeff_add,coeff_C_mul,coeff_X_pow]
  all_goals rfl

/-- Positivity is transported for every coordinate, without a continuity
assumption on the selected source of the layer. -/
theorem Shift.Layer.full (s : Layer K) (hw : ∀ j, K.lower j < K.upper j) :
    ∀ j, s.source.lower j < s.source.upper j := by
  intro j
  have he : evenWidth s.source = C s.r * taylor s.c (evenWidth K) := by
    rw [← evenEnd_gap,s.even_end,s.even_end,even_upper,even_lower,add_sub_cancel_left]
  have ho : oddWidth s.source = taylor s.c (oddWidth K) := by
    rw [← oddEnd_gap,s.odd_end,s.odd_end,odd,odd,← map_sub,oddEnd_gap]
  have hv : 0 < width K j := sub_pos.mpr (hw j)
  apply sub_pos.mp
  change 0 < width s.source j
  rw [width_as_axis] at hv ⊢
  split_ifs at hv ⊢
  · rw [he,coeff_C_mul]
    exact mul_pos s.hr (taylor_positive s.hc (fun i ↦ (width_coeff_nonneg K i).1) hv)
  · rw [ho]
    exact taylor_positive s.hc (fun i ↦ (width_coeff_nonneg K i).2) hv

/-- The entire reduction can retain positive ordinary widths. The last
limit need not itself be strictly stable. -/
theorem full_failure_reduction (hf : ¬ P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K, FiniteBranch W) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ u : Shift.Run K, u.BoundaryBranch) := by
  obtain ⟨J,hw,⟨W⟩⟩ := full_witness hf
  by_cases hc : W.chart = .positive
  · rcases Shift.Run.select W hc with ⟨s,_,hs⟩ | ⟨u,_⟩
    · exact Or.inl ⟨s.source,s.full hw,s.witness,s.witness.finite_branch hs⟩
    · obtain ⟨φ,h,⟨g⟩⟩ := u.select_track
      exact Or.inr ⟨J,hw,u.subrun h,Shift.Run.boundary_branch g⟩
  · exact Or.inl ⟨J,hw,W,W.finite_branch hc⟩

end
end SPR.N8
