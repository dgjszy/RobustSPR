import SPR.N9.DoubleFour.Chord
import SPR.N9.Horizontal.Lift
import SPR.N9.Ratio.Cubic

/-!
# Strict decrease at the two common poles forces strict decrease of the late quadratic
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout 5)

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


set_option maxHeartbeats 800000 in
theorem descends : p.eval L.d < p.eval L.c := by
  have hp := h.pos (L.pos_c true)
  have hq := h.pos (L.pos_d true)
  have he := L.joint true
  have ht := L.joint false
  have hi := L.floor_four
  change growth L.c L.d L.Q = _ at he
  change growth L.c L.d L.R = _ at ht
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
    linarith! only [he,ht,hm,hi,step_left L.cd L.ra L.ac,step_left L.cd L.αb L.bc,
      step_middle L.cu (L.ui.trans L.iβ) L.βd,step_middle L.cv L.vs L.sd,
      step_right L.cd L.dh L.hx,step_right L.cd L.dγ L.γy,
      step_neg L.cd L.dl,step_neg L.cd (L.dy₅.trans L.yζ)]
  exact (Real.log_lt_log_iff hq hp).mp (sub_neg.mp hn)

theorem starts (S : Tilt.Split p) : S.A.m < L.a :=
  S.first_center L.low.pos (h.pos (L.one_pos L.low)) h.start_rate

theorem outside (S : Tilt.Split p) : S.B.val L.d < S.B.val L.c := by
  by_contra! he
  have hi : S.A.val L.c ≤ S.A.val L.d := by
    rw [← sub_nonneg,S.A.delta]
    exact mul_nonneg (sub_nonneg.mpr L.cd.le)
      (by linarith only [h.starts S,L.ac,L.cd])
  have hg := h.descends
  rw [S.equation,S.equation] at hg
  have ha := mul_le_mul_of_nonneg_left (add_le_add_left L.cd.le S.θ) S.qp.le
  have hn := (mul_pos S.qp (add_pos L.dp S.tp)).le
  exact hg.not_ge (mul_le_mul (mul_le_mul ha hi (S.A.nn L.cp.le) hn) he
    (S.B.nn L.cp.le) (mul_nonneg hn (S.A.nn L.dp.le)))

theorem suffix (S : Tilt.Split p) : L.c < S.B.m := by
  have hi := sub_neg.mpr (h.outside S)
  rw [S.B.delta] at hi
  have he := neg_of_mul_neg_right hi (sub_nonneg.mpr L.cd.le)
  linarith only [he,L.cd]

end Residual

end
end SPR.N9.Crown.Layout

