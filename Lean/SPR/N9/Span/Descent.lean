import SPR.N9.Span.Square
import SPR.N9.Span.Slope
import SPR.N8.Twin.Chords
import SPR.N9.Prism.Quartic
import SPR.N9.DoubleFour.Square
import SPR.N8.Twin.Coefficients

/-!
# A falling common reading on the shifted quartic
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

theorem ad : L.a < L.d := L.ac.trans L.cd
theorem αd : L.α < L.d := L.αc.trans L.cd
theorem ud : L.u < L.d := L.uv.trans L.vd
theorem yl : L.y < L.l := L.yj.trans L.jl
theorem yζ : L.y < L.ζ := L.yj.trans L.jζ
theorem hy : L.h < L.y := L.hx.trans L.xy
theorem βd : L.β < L.d := L.βv.trans L.vd

def line (_ : ℝ) := L.intercept

theorem dp : 0 < L.d := L.cp.trans L.cd
theorem line_pos {t : ℝ} (_ht : 0 < t) : 0 < L.line t := L.intercept_pos

namespace Residual
variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem descends : p.eval L.d < p.eval L.c := by
  have hp := h.pos (L.pos_c false)
  have hq := h.pos (L.pos_d false)
  have he := L.joint false
  have ht := L.joint true
  have hi := DoubleFour.four_square (L := L.line) L.lower_eval (L.line_pos L.cp)
    (L.line_pos L.dp) L.ab L.bc L.cd L.dx L.xy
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
      step_neg L.cd L.dl,step_neg L.cd (L.dy.trans L.yζ)]
  exact (Real.log_lt_log_iff hq hp).mp (sub_neg.mp hn)

open SPR.N8.Twin

theorem factor_pair : Nonempty (Prism.Split p) := by
  obtain ⟨A,B,he⟩ := split h.sheet.degree h.top_pos ⟨h.pos L.whole,h.sheet.nonneg⟩
  rcases le_total A.m B.m with hr|hr
  · exact ⟨A,B,hr,h.top_pos,he⟩
  exact ⟨B,A,hr,h.top_pos,fun t ↦ (he t).trans (mul_right_comm _ _ _)⟩

variable (S : Prism.Split p)

omit h in
theorem rate {x : ℝ} (hx : 0 < x) (hp : 0 < p.eval x) :
    p.derivative.eval x / p.eval x =
      2*(x-S.A.m)/S.A.val x + 2*(x-S.B.m)/S.B.val x := by
  have hb := (S.above hx hp).2
  have ha := pos_of_mul_pos_right
    (pos_of_mul_pos_left ((S.equation x).symm ▸ hp : 0 < p.coeff 4*S.A.val x*S.B.val x)
      hb.le) S.qp.le
  have h₄ := S.qp
  rw [S.jet hx,S.equation]
  unfold Prism.Split.g Prism.Split.rate
  field_simp
  unfold Pair.val quad
  ring

theorem starts_left : S.A.m < L.a := by
  by_contra! hh
  have he := h.start_rate
  rw [rate S L.low.pos (h.pos (L.two_pos L.low))] at he
  exact he.not_ge (add_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith only [hh]) (S.A.nn L.low.pos.le))
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [hh,S.order]) (S.B.nn L.low.pos.le)))

theorem ends_right : L.c < S.B.m := by
  by_contra! hh
  have he (M : Pair) (hm : M.m ≤ L.c) : M.val L.c ≤ M.val L.d := by
    rw [← sub_nonneg,M.delta]
    exact mul_nonneg (sub_nonneg.mpr L.cd.le) (by linarith only [hm,L.cd])
  have hg := h.descends
  rw [S.equation,S.equation] at hg
  exact hg.not_ge (mul_le_mul (mul_le_mul_of_nonneg_left
    (he S.A (S.order.trans hh)) S.qp.le) (he S.B hh) (S.B.nn L.cp.le)
    (mul_nonneg S.qp.le (S.A.nn L.dp.le)))

theorem outside (S : Prism.Split p) : S.B.val L.d < S.B.val L.c := by
  by_contra! he
  have hi : S.A.val L.c ≤ S.A.val L.d := by
    rw [← sub_nonneg,S.A.delta]
    exact mul_nonneg (sub_nonneg.mpr L.cd.le)
      (by linarith only [h.starts_left S,L.ac,L.cd])
  have hg := h.descends
  rw [S.equation,S.equation] at hg
  exact hg.not_ge (mul_le_mul (mul_le_mul_of_nonneg_left hi S.qp.le) he
    (S.B.nn L.cp.le) (mul_nonneg S.qp.le (S.A.nn L.dp.le)))

end Residual
end
end SPR.N9.Span.Layout

