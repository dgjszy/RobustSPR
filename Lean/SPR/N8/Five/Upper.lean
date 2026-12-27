import SPR.N8.Five.Line

/-!
# Locating the zero of the other interpolant past y
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Line

variable {B : Data} (F : Line B)

def gap (t : ℝ) := F.f t*B.V t-B.D.eval t

theorem other (hp : B.H.eval B.p + F.f B.p * B.V B.p > 0) :
    ∃ Ω, B.y < Ω ∧ Ω < B.p ∧
      ∀ t, F.gap t = (F.w - B.D.coeff 3) * ((t - Ω) * B.U t) := by
  have h : Form 3 (F.w-B.D.coeff 3) F.gap := by
    simpa only [mul_one,gap] using! (F.form.mul B.Vform).sub (Form.poly B.dd)
  have hu : F.gap B.u = 0 := sub_eq_zero.mpr F.u
  have hv : F.gap B.v = 0 := sub_eq_zero.mpr F.v
  have hy : F.gap B.y < 0 := by simpa [gap,Layout.V] using B.dw.pos B.y B.ypos
  have he : 0 < F.gap B.p := by
    unfold gap
    linarith only [hp,B.hp]
  obtain ⟨Ω,hy,hp,hz⟩ := h.root B.yp hy he
  have hc := h.cubic hu hv hz B.uv (B.vy.trans hy)
  refine ⟨Ω,hy,hp,fun t => ?_⟩
  rw [hc,Layout.U]
  ring

end Line

end
end SPR.N8.Five
