import SPR.N9.Pivot.Nodes
import SPR.N9.Ratio.Residual

/-!
# Removing the two squares after a single positive rescaling
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central SPR.General.RadiusBound Filter

variable {S : ℝ[X]} {K : ℝ}

theorem nonneg_fifth (h : Sheet S 5) : 0 ≤ S.coeff 5 := by
  by_contra! he
  have hd := h.degree.antisymm (le_natDegree_of_ne_zero he.ne)
  have hp : 0 < S.degree := by
    rw [degree_eq_natDegree (show S ≠ 0 by intro hz; simp [hz] at he),hd]
    norm_num
  have hl : S.leadingCoeff ≤ 0 := by rw [leadingCoeff,hd]; exact he.le
  obtain ⟨t,ht,hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((S.tendsto_atBot_of_leadingCoeff_nonpos hp hl).eventually_lt_atBot 0)).exists
  exact hv.not_ge (h.nonneg _ ht.le)

theorem extract (L : Layout) (h : Sheet S 9) (hk : 0 < K)
    (hu : S.eval L.u = 0) (hv : S.eval L.v = 0) : ∃ p, Body L S p K := by
  have hm : StrictMono ![L.u,L.v] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact L.uv
  have hp (i : Fin 2) : 0 < ![L.u,L.v] i := L.up.trans_le (hm.monotone (Fin.zero_le i))
  have hs : Sheet (C K⁻¹ * S) 9 := by
    refine ⟨(natDegree_C_mul_le K⁻¹ S).trans h.degree,fun t ht ↦ ?_⟩
    rw [eval_mul,eval_C]
    exact mul_nonneg (inv_pos.mpr hk).le (h.nonneg t ht)
  have hz (i : Fin 2) : (C K⁻¹ * S).eval (![L.u,L.v] i) = 0 := by
    rw [eval_mul]
    refine mul_eq_zero_of_right _ ?_
    fin_cases i
    · exact hu
    exact hv
  obtain ⟨p,he,hp⟩ := Sheet.divide (m := 5) hs hm.injective hp hz
  refine ⟨p,hk,hp.degree,nonneg_fifth hp,hp.nonneg,fun t ↦ ?_⟩
  have hh := congrArg (eval t) he
  simp only [eval_mul,eval_C,eval_pow,eval_nodeProduct,Fin.prod_univ_two] at hh
  have hf : K⁻¹ * S.eval t = ((t-L.u)*(t-L.v))^2 * p.eval t := hh
  rw [← mul_inv_cancel_left₀ hk.ne' (S.eval t),hf]
  ring

end
end SPR.N9.Pivot

