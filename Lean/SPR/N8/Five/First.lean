import SPR.N8.Five.Interp
import SPR.N8.Five.Parts

/-!
# A quartic projection of both spectra across the central pairs
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

def A (t : ℝ) := B.V t*B.R B.L t+B.γ*I.ω*((t-I.β)*B.T t)
def A₁ (t : ℝ) := B.U t*B.Q₀ t+B.γ*I.ω*I.ζ*((t-I.Ω)*B.T t)

theorem cross (t : ℝ) : B.V t * I.A t = B.U t * I.A₁ t := by
  have hh := B.odd t
  rw [I.gap,Layout.S] at hh
  unfold A A₁
  linear_combination hh

theorem degreeA : Form 6 1 I.A := by
  have h := (((Form.linear I.β).mul B.Tform).times (B.γ*I.ω)).raise
    (show 1+4 < 6 by decide)
  simpa only [mul_one,add_zero] using! (B.Vform.mul B.Rform).add h

theorem degreeA₁ : Form 6 1 I.A₁ := by
  have h := (((Form.linear I.Ω).mul B.Tform).times (B.γ*I.ω*I.ζ)).raise
    (show 1+4 < 6 by decide)
  simpa only [mul_one,add_zero] using! (B.Uform.mul B.qform).add h

theorem project : ∃ W, Form 4 1 W ∧ (∀ t, I.A t = B.U t * W t) ∧
    ∀ t, I.A₁ t = B.V t * W t := by
  have hz {t : ℝ} (ht : t < B.x) (hu : B.U t = 0) : I.A t = 0 :=
    (mul_eq_zero.mp ((I.cross t).trans (by rw [hu,zero_mul]))).resolve_left
      (B.Vearly ht).ne'
  obtain ⟨W,hw,he⟩ := Form.pair (n := 4) I.degreeA (hz B.ux (by simp [Layout.U]))
    (hz B.vx (by simp [Layout.U])) B.uv
  refine ⟨W,hw,he,?_⟩
  have hc := (B.Vform.mul hw).continuous
  have hd := I.degreeA₁.continuous
  apply Data.cancel hd hc (a := B.v)
  apply Data.cancel ((continuous_id'.sub continuous_const).mul hd)
    ((continuous_id'.sub continuous_const).mul hc) (a := B.u)
  intro t
  have hh := I.cross t
  rw [he,Layout.U] at hh
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination -hh

end Interp

end
end SPR.N8.Five
