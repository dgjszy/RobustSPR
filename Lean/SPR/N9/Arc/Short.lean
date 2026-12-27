import SPR.N9.Arc.Transfer
import SPR.N9.Arc.Middle

/-!
# An upper bound for the second weak odd root from two chords
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

private theorem tight {a b d : ℝ} (hp : 0 < a) (hb : a < b) (hd : b < d)
    (h : step a b 0 + step a b d < 0) : d < a + b := by
  have h₁ := hp.trans hb
  have h₂ := sub_pos.mpr hd
  have h₃ := sub_pos.mpr (hb.trans hd)
  have he : b * (d-b) < a * (d-a) := by
    rw [← Real.log_lt_log_iff (mul_pos h₁ h₂) (mul_pos hp h₃),
      Real.log_mul h₁.ne' h₂.ne',Real.log_mul hp.ne' h₃.ne']
    rw [step,step,sub_zero,sub_zero,← neg_sub d b,← neg_sub d a,change_neg] at h
    unfold changeLog at h
    linarith only [h]
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp
  linarith only [he]

namespace Line

variable {L} {q : ℝ[X]} (h : L.Line q)
include h

theorem short (u : Pin L.D 3 false) (v : Pin L.D 3 true) : L.d < u.t + v.t := by
  have ub := L.bc.trans (L.cu u)
  have uv := L.uv u v
  have vx := (L.vd v).trans L.dx
  have vy := vx.trans L.xy
  have vw := vy.trans L.yw
  have he := h.chord (L.τb.trans ub) uv vx
  have hh := h.transported ub uv vy
  have h₁ := step_left uv (L.τb.trans L.bc) (L.cu u)
  have h₂ := step_left uv (L.τa.trans (L.aρ.trans L.ρη)) (L.ηb.trans ub)
  have h₃ := step_right uv vx L.xB
  have h₄ := step_right uv vx (L.xy.trans L.yj)
  have h₅ := step_right uv vy (L.yN.trans L.Nz)
  have h₆ := step_right uv vw L.wo
  have h₇ := step_neg uv vw
  apply tight u.pos uv (L.vd v)
  linarith! only [he,hh,h₁,h₂,h₃,h₄,h₅,h₆,h₇,L.middle u v]

end Line

end Layout

end
end SPR.N9.Arc

