import SPR.N9.Spur.Interp

/-!
# The interpolant retains all four projected poles
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Interp

variable {B : Data} (I : Interp B)

def A (t : ℝ) := B.V t * B.R B.L t + B.γ * I.ω * ((t - I.β) * B.T t)
def A₁ (t : ℝ) := B.U t * B.Q₀ t + B.γ * I.ω * I.ζ * ((t + I.ρ) * (t - I.Ω) * core B.toLayout t)

theorem cross (t : ℝ) : B.V t * I.A t = B.U t * I.A₁ t := by
  have hh := B.odd t
  rw [I.gap,Layout.S] at hh
  unfold A A₁ Layout.T core
  unfold core at hh
  linear_combination hh

theorem degreeA : Form 6 1 I.A := by
  have h := (((Form.linear I.β).mul B.Tform).times (B.γ * I.ω)).raise
    (show 1 + 4 < 6 by decide)
  simpa only [mul_one,add_zero] using! (B.Vform.mul B.Rform).add h

theorem degreeA₁ : Form 6 1 I.A₁ := by
  have h := ((((Form.linear (-I.ρ)).mul (Form.linear I.Ω)).mul B.coreForm).times
    (B.γ * I.ω * I.ζ)).raise
    (show 1 + 1 + 3 < 6 by decide)
  simpa only [mul_one,add_zero,sub_neg_eq_add] using! (B.Uform.mul B.qform).add h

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
  apply Five.Data.cancel hd hc (a := B.v)
  apply Five.Data.cancel ((continuous_id'.sub continuous_const).mul hd)
    ((continuous_id'.sub continuous_const).mul hc) (a := B.u)
  intro t
  have hh := I.cross t
  rw [he,Layout.U] at hh
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination -hh

end Interp

/-- Both identities hold as functions on the entire real line. -/
structure Project {B : Data} (I : Interp B) where
  W : ℝ → ℝ
  form : Form 4 1 W
  one : ∀ t, I.A t = B.U t * W t
  two : ∀ t, I.A₁ t = B.V t * W t

theorem Interp.projection {B : Data} (I : Interp B) : Nonempty (Project I) := by
  obtain ⟨W,hw,he,hg⟩ := I.project
  exact ⟨⟨W,hw,he,hg⟩⟩


end
end SPR.N9.Spur

