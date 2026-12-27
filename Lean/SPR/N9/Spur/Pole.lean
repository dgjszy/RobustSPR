import SPR.N9.Spur.Rising

/-!
# Both simple factors of the upper interpolant and the interval of the negative root
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

theorem four {a u v x y : ℝ} {f : ℝ → ℝ} (h : Form 4 a f)
    (hu : f u = 0) (hv : f v = 0) (hx : f x = 0) (hy : f y = 0)
    (huv : u < v) (hvx : v < x) (hxy : x < y) :
    ∀ t, f t = (t - u) * (a * ((t - v) * (t - x) * (t - y))) := by
  obtain ⟨g,hg,he⟩ := h.cut hu
  rw [he] at hv hx hy
  have eq := hg.cubic ((mul_eq_zero.mp hv).resolve_left (sub_pos.mpr huv).ne')
    ((mul_eq_zero.mp hx).resolve_left (sub_pos.mpr (huv.trans hvx)).ne')
    ((mul_eq_zero.mp hy).resolve_left (sub_pos.mpr (huv.trans (hvx.trans hxy))).ne') hvx hxy
  intro t
  rw [he,eq]

namespace Line

variable {B : Data} (F : Line B)

def gap (t : ℝ) := t * (F.f t * B.V t) - B.D.eval t

theorem other (R : Form.Rising F.diff (B.H.coeff 3 + F.w) B.u B.v B.x B.y) :
    ∃ ρ Ω, 0 < ρ ∧ ρ < B.ε ∧ B.y < Ω ∧ Ω < B.p ∧
      ∀ t, F.gap t = (F.w - B.D.coeff 4) * ((t + ρ) * (t - Ω) * B.U t) := by
  have h : Form 4 (F.w - B.D.coeff 4) F.gap := by
    simpa only [mul_one,one_mul,sub_zero,gap] using!
      ((Form.linear 0).mul (F.form.mul B.Vform)).sub (Form.poly B.dw.degree)
  have hu : F.gap B.u = 0 := by rw [gap,F.u,mul_div_cancel₀ _ B.upos.ne',sub_self]
  have hv : F.gap B.v = 0 := by rw [gap,F.v,mul_div_cancel₀ _ B.vpos.ne',sub_self]
  have hy : F.gap B.y < 0 := by simpa [gap,Layout.V] using B.dw.pos B.y B.ypos
  have he : 0 < F.gap B.p := by
    have hh := mul_pos B.ppos (R.right B.yp.le)
    unfold diff at hh
    unfold gap
    linarith only [hh,B.hp]
  have hn := neg_neg_of_pos B.ep
  have h₀ : F.gap 0 < 0 := by simpa [gap] using B.d0
  have hb : 0 < F.gap (-B.ε) := by
    have hh := mul_pos_of_neg_of_neg hn (R.left (hn.trans B.upos).le)
    unfold diff at hh
    unfold gap
    linarith only [hh,B.below_zero]
  obtain ⟨Ω,hy,hp,hz⟩ := h.root B.yp hy he
  obtain ⟨s,hs,ho,hg⟩ := h.down hn hb h₀
  have hc := four h hg hu hv hz (ho.trans B.upos) B.uv (B.vy.trans hy)
  refine ⟨-s,Ω,neg_pos.mpr ho,by linarith only [hs],hy,hp,fun t => ?_⟩
  rw [hc,Layout.U]
  ring

end Line

end
end SPR.N9.Spur

