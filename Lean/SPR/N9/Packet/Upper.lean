import SPR.N9.Short.Rates
import SPR.N8.Twin.Ratios

/-!
# Two early marks force a genuine octic spectrum
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio SPR.N8

noncomputable section

variable (L : Layout 3)


namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

open Quintic

theorem lead_eq : p.coeff 4 = L.Q.coeff 8 := by
  have hh : Terms p 3 (p.coeff 4) (p.coeff 3) := ⟨h.sheet.degree,rfl,rfl⟩
  have he := (((hh.times L.u).times L.v).times L.u).times L.v
  rw [h.factor]
  convert he.top.symm using 2
  ring

open Filter

theorem lead_pos : 0 < p.coeff 4 := by
  have hn : 0 ≤ p.coeff 4 := by
    by_contra! he
    have hd := h.sheet.degree.antisymm (le_natDegree_of_ne_zero he.ne)
    have hp : 0 < p.degree := by
      rw [degree_eq_natDegree (show p ≠ 0 by intro hz; simp [hz] at he),hd]
      norm_num
    have hl : p.leadingCoeff ≤ 0 := by rw [leadingCoeff,hd]; exact he.le
    obtain ⟨t,ht,hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((p.tendsto_atBot_of_leadingCoeff_nonpos hp hl).eventually_lt_atBot 0)).exists
    exact hv.not_ge (h.sheet.nonneg _ ht.le)
  have ht := Head.cap h.sheet.degree hn (h.sheet.nonneg _ L.rp.le)
    (h.sheet.nonneg _ (L.rp.trans (L.rc.trans L.cγ)).le) L.ra L.ab L.bc L.cx
    L.xy L.yγ L.γj.le h.rising h.falling
  exact pos_of_mul_pos_left ((h.base L.rc L.cγ (L.pos_c true)).trans ht)
    (add_pos (sub_pos.mpr L.ac) (sub_pos.mpr L.bc)).le

theorem split : Head.Split L.Q p L.u L.v := by
  refine ⟨⟨h.pos L.whole,h.sheet.nonneg⟩,h.sheet.degree,h.lead_eq,fun t => ?_⟩
  rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C]
  ring

open Set Topology
/-- The extra slope from the ordinary width rules out a nonpositive start. -/
theorem no_paid : ¬ Early.Paid L.Q L.a L.b L.u L.v := by
  intro hh
  obtain ⟨g,j,hg,he⟩ := hh 1 (zero_lt_one' ℝ)
  have hu := L.ab.trans L.bu
  have ht : (fun t => t * g t) =ᶠ[𝓝 L.a] (fun t => p.eval t) := by
    filter_upwards [Ioo_mem_nhds L.low.pos hu] with t h₀
    have h₁ := sub_pos.mpr h₀.2
    have h₂ := sub_pos.mpr (h₀.2.trans L.uv)
    have hv := he t h₀.1
    rw [h.split.factor,one_mul,mul_right_comm (p.eval t)] at hv
    exact (mul_right_cancel₀ (pow_ne_zero 2 h₁.ne')
      (mul_right_cancel₀ (pow_ne_zero 2 h₂.ne') hv)).symm
  have hd := ((hasDerivAt_id' L.a).mul hg.diff).congr_of_eventuallyEq ht.symm
  have hd' := hd.unique (p.hasDerivAt L.a)
  have hr := (div_lt_div_iff₀ L.low.pos (h.pos (L.one_pos L.low))).mp h.start_rate
  rw [← hd',← ht.eq_of_nhds] at hr
  linarith only [hr,mul_nonneg (sq_nonneg L.a) (mul_nonneg hg.pos.le hg.slope)]

end Residual

theorem octic : 0 < L.Q.coeff 8 := by
  obtain ⟨p,h⟩ := L.extract
  exact h.lead_eq ▸ h.lead_pos

end
end SPR.N9.Short.Layout

