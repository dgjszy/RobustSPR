import SPR.N9.Quartet.Interpolation

/-!
# A single second quadratic is determined by the same width
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Interp

variable {L : Frame} (I : Interp L)

theorem split : ∃ b, Form 2 (-(1 + L.W.coeff 4)) b ∧
    ∀ t, I.a t * L.V t - L.W.eval t = L.U t * b t := by
  have h : Form (2 + 2) (-(1 + L.W.coeff 4)) (fun t ↦ I.a t * L.V t - L.W.eval t) := by
    rw [neg_add,←sub_eq_add_neg]
    simpa only [mul_one] using (I.form.mul L.Vf).sub (Form.poly L.widths)
  exact h.pair (sub_eq_zero.mpr I.u) (sub_eq_zero.mpr I.v) L.uv

theorem upper : ∃ Ω Z, L.y < Ω ∧ Ω < L.N₁ ∧ L.o₁ < Z ∧
    ∀ t, L.W.eval t = I.a t * L.V t - (1 + L.W.coeff 4) * (t - Ω) * (Z - t) * L.U t := by
  obtain ⟨b,hf,hb⟩ := I.split
  obtain ⟨k,⟨R⟩⟩ := I.rises
  have hy : b L.y < 0 := by
    have he := hb L.y
    simp only [Frame.V,sub_self,mul_zero] at he
    apply neg_of_mul_neg_right _ (L.late L.vy).le
    linarith only [L.positive L.ypos,he]
  have h {t : ℝ} (h : L.y < t) (hz : L.H₁.eval t = 0) : 0 < b t := by
    have ha := R.right h.le
    rw [L.upperEq] at hz
    unfold err at ha
    apply pos_of_mul_pos_right _ (L.late (L.vy.trans h)).le
    linarith only [ha,hz,hb t]
  obtain ⟨Ω,Z,ho,hz,hl,hp⟩ := parabola hf (add_pos_of_pos_of_nonneg zero_lt_one
    (L.ok.widths true 4)) hy (h L.yN₁ (L.ok.root true true 2))
    (h (L.yN₁.trans L.N₁o₁) (L.ok.root true true 3)) L.yN₁ L.N₁o₁.le
  refine ⟨Ω,Z,ho,hz,hl,fun t ↦ ?_⟩
  rw [← hp]
  linear_combination -hb t

end Interp

end
end SPR.N9.Quartet

