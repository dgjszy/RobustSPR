import SPR.N9.Pivot.Odd
import SPR.N9.Pivot.End

/-!
# The two true odd readings force the long interval
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central

namespace Fifth

variable {L : Layout} {S p : ℝ[X]} {K m Z o : ℝ} (h : Fifth L S p K m Z o)
local notation "G" => read p L.N L.n

include h


omit h in
theorem inner (A : Layout) (hs : A.a - A.e ≤ A.s - A.b) :
    0 ≤ step A.e A.s A.a + step A.e A.s A.b := by
  have hb := A.ea.trans A.ab
  have h₁ := Real.log_le_log (sub_pos.mpr A.ea) hs
  have h₂ := Real.log_le_log (sub_pos.mpr hb) (show A.b-A.e ≤ A.s-A.a by linarith only [hs])
  unfold step changeLog
  rw [← neg_sub A.a A.e,← neg_sub A.b A.e,Real.log_neg_eq_log,Real.log_neg_eq_log]
  linarith only [h₁,h₂]

theorem odds : changeLog (G L.e) (G L.s) =
    step L.e L.s L.c + step L.e L.s L.d + step L.e L.s L.j +
    step L.e L.s L.ξ + step L.e L.s L.β + step L.e L.s Z + step L.e L.s o -
    step L.e L.s L.n - 2 * step L.e L.s L.u - 2 * step L.e L.s L.v := by
  have h₁ := L.sd.trans L.dN
  have h₂ := L.ed.trans L.dN
  have he := h.toBody.log_at L.ep h₂ h.pos_e (eu L).ne ((eu L).trans L.uv).ne
  have hs := h.toBody.log_at L.sp h₁ h.pos_s L.su.ne (L.su.trans L.uv).ne
  rw [h.odd_log L.ep (es L).le L.ec.ne' (L.ea.trans L.aξ).ne' h.toValues.at_e] at he
  rw [h.odd_log L.sp le_rfl (L.ca.trans (L.ab.trans L.bs)).ne (L.ξb.trans L.bs).ne
    h.toValues.at_s] at hs
  unfold step changeLog
  linarith only [hs,he]

theorem compare_odd (hh : L.a - L.e ≤ L.s - L.b) :
    G L.e * ((L.u-L.e)*(L.d-L.s)) ≤ G L.s * ((L.u-L.s)*(L.d-L.e)) := by
  have ht := es L
  have h₁ := step_middle L.ec L.ca (L.ab.trans L.bs)
  have h₂ := step_middle (L.ea.trans L.aξ) L.ξb L.bs
  have h₃ := step_right ht L.su (L.ui.trans L.iβ)
  have h₄ := step_right ht (L.su.trans L.uv) L.vd
  have h₅ := step_right ht (L.su.trans L.uv)
    (L.vd.trans (L.dx.trans (L.xy.trans (L.yh.trans L.hj))))
  have h₆ := step_right ht (L.sd.trans (L.dN.trans L.Nn)) h.nz
  have h₇ := step_right ht L.sd (L.dN.trans (L.Nn.trans h.no))
  have hm : step L.e L.s L.d - step L.e L.s L.u ≤ changeLog (G L.e) (G L.s) := by
    linarith only [h.odds,inner L hh,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have he := h.toBody.above L.ep (L.ed.trans L.dN) h.pos_e
  have hs := h.toBody.above L.sp (L.sd.trans L.dN) h.pos_s
  have hp := mul_pos (sub_pos.mpr (eu L)) (sub_pos.mpr L.sd)
  have hq := mul_pos (sub_pos.mpr L.su) (sub_pos.mpr L.ed)
  rw [← Real.log_le_log_iff (mul_pos he hp) (mul_pos hs hq),
    Real.log_mul he.ne' hp.ne',Real.log_mul hs.ne' hq.ne',
    Real.log_mul (sub_pos.mpr (eu L)).ne' (sub_pos.mpr L.sd).ne',
    Real.log_mul (sub_pos.mpr L.su).ne' (sub_pos.mpr L.ed).ne']
  unfold step changeLog at hm
  rw [← neg_sub L.d L.e,← neg_sub L.d L.s,← neg_sub L.u L.e,← neg_sub L.u L.s] at hm
  simp only [Real.log_neg_eq_log] at hm
  linarith only [hm]

theorem separation (hl : L.N < L.l) :
    (L.h - L.d) * (L.k - L.d) < (L.d - L.u) * (L.d - L.v) := by
  by_contra! hs
  exact (h.estimate hl hs).impossible h.compare_odd

end Fifth

end
end SPR.N9.Pivot

