import SPR.N9.Short.Four
import SPR.N9.Ratio.Cubic

/-!
# Strict decrease at the two common poles excludes a missing leading term
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable (L : Layout 5)

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


theorem descends : p.eval L.d < p.eval L.c := by
  have hp := h.pos (L.pos_c true)
  have hq := h.pos (L.pos_d true)
  have he := L.joint true
  have ht := L.joint false
  have hi := DoubleFour.four_square (L := L.line) L.lower_eval (L.line_pos L.cp)
    (L.line_pos L.dp) L.ab L.bc L.cd L.dx L.xy₅
  have hh : changeLog (L.line L.c) (L.line L.d) = 0 := sub_self _
  change growth L.c L.d L.Q = _ at he
  change growth L.c L.d L.R = _ at ht
  rw [hi,hh,zero_add] at ht
  have hm : growth L.c L.d L.Q =
      2 * (step L.c L.d L.u + step L.c L.d L.v) + growth L.c L.d p := by
    have hx : ∀ x y : ℝ, x ≠ y → (X-C y).eval x ≠ 0 := by
      intro x y hxy
      simpa using sub_ne_zero.mpr hxy
    have hu := hx _ _ L.cu.ne
    have hv := hx _ _ L.cv.ne
    have hu' := hx _ _ L.ud.ne'
    have hv' := hx _ _ L.vd.ne'
    rw [h.factor,growth_mul (by rw [eval_pow,eval_mul]; exact pow_ne_zero 2 (mul_ne_zero hu hv))
      (by rw [eval_pow,eval_mul]; exact pow_ne_zero 2 (mul_ne_zero hu' hv')) hp.ne' hq.ne',
      growth_sq,growth_mul hu hu' hv hv']
    simp only [growth,eval_sub,eval_X,eval_C,step]
  have hn : growth L.c L.d p < 0 := by
    linarith! only [he,ht,hm,step_left L.cd L.ra L.ac,step_left L.cd L.αb L.bc,
      step_middle L.cu (L.ui.trans L.iβ) L.βd,step_middle L.cv L.vs L.sd,
      step_right L.cd L.dh L.hx,step_right L.cd L.dγ L.γy,
      step_neg L.cd L.dl,step_neg L.cd (L.dy₅.trans L.yζ)]
  exact (Real.log_lt_log_iff hq hp).mp (sub_neg.mp hn)

open Filter

theorem quartic_pos : 0 < p.coeff 4 := by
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
  apply lt_of_le_of_ne hn
  intro hz
  have hr : Sheet p 3 := ⟨Quintic.Terms.below ⟨h.sheet.degree,hz.symm,rfl⟩,h.sheet.nonneg⟩
  have ha : 0 < L.a := L.low.pos
  have hd := h.start_rate
  rw [div_lt_div_iff₀ ha (h.pos (L.one_pos L.low)),one_mul] at hd
  have hf : p = C (p.coeff 0) + C (p.coeff 1)*X + C (p.coeff 2)*X^2 + C (p.coeff 3)*X^3 := by
    apply Polynomial.funext
    intro x
    simpa using hr.cubic x
  have he : p.derivative.eval L.a = p.coeff 1 + 2*p.coeff 2*L.a + 3*p.coeff 3*L.a^2 := by
    conv => lhs; rw [hf]
    simp [derivative_pow]
    ring
  rw [hr.cubic,he] at hd
  have hv : p.coeff 0 < L.a*L.a*(p.coeff 2+(L.a+L.a)*p.coeff 3) := by
    linarith only [hd]
  have hi := pos_of_mul_pos_right (hr.outer.1.trans_lt hv) (mul_pos ha ha).le
  have hj := hv.trans_le (mul_le_mul (mul_le_mul L.ac.le L.ad.le ha.le L.cp.le)
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (add_le_add L.ac.le L.ad.le) hr.outer.2) _) hi.le (mul_pos L.cp L.dp).le)
  linarith only [hr.chord L.c L.d,mul_lt_mul_of_pos_left hj (sub_pos.mpr L.cd),
    mul_lt_mul_of_pos_left h.descends L.cp,mul_lt_mul_of_pos_right L.cd (h.pos (L.pos_c true))]

end Residual

end
end SPR.N9.Short.Layout

