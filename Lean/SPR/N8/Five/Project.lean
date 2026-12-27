import SPR.N8.Five.First

/-!
# The companion cubic from a second division at u and v
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

/-- Both identities hold as functions on the entire real line. -/
structure Project {B : Data} (I : Interp B) where
  W : ℝ → ℝ
  form : Form 4 1 W
  one : ∀ t, I.A t = B.U t*W t
  two : ∀ t, I.A₁ t = B.V t*W t

theorem Interp.projection {B : Data} (I : Interp B) : Nonempty (Project I) := by
  obtain ⟨W,hw,he,hg⟩ := I.project
  exact ⟨⟨W,hw,he,hg⟩⟩

namespace Project

variable {B : Data} {I : Interp B} (P : Project I)

def N (t : ℝ) := (t-I.β)*P.W t+I.ζ*((t-I.Ω)*B.R B.L t)

theorem cross (t : ℝ) : B.V t * P.N t =
    B.U t * ((t - I.β) * B.Q₀ t + I.ζ * (t - I.Ω) * P.W t) := by
  have h := P.one t
  have k := P.two t
  unfold Interp.A at h
  unfold Interp.A₁ at k
  unfold N
  linear_combination I.ζ*(t-I.Ω)*h - (t-I.β)*k

theorem cut : ∃ C, Form 3 (1 + I.ζ) C ∧ (∀ t, P.N t = B.U t * C t) ∧
    ∀ t, (t - I.β) * B.Q₀ t + I.ζ * (t - I.Ω) * P.W t = B.V t * C t := by
  have h : Form 5 (1+I.ζ) P.N := by
    simpa only [mul_one] using! ((Form.linear I.β).mul P.form).add
      (((Form.linear I.Ω).mul B.Rform).times I.ζ)
  have hz {t : ℝ} (ht : t < B.x) (hu : B.U t = 0) : P.N t = 0 :=
    (mul_eq_zero.mp ((P.cross t).trans (by rw [hu,zero_mul]))).resolve_left
      (B.Vearly ht).ne'
  obtain ⟨C,hc,he⟩ := Form.pair (n := 3) h (hz B.ux (by simp [Layout.U]))
    (hz B.vx (by simp [Layout.U])) B.uv
  refine ⟨C,hc,he,?_⟩
  have hf := (((Form.linear I.β).mul B.qform).add
    (((Form.linear I.Ω).times I.ζ).mul P.form)).continuous
  have hg := (B.Vform.mul hc).continuous
  apply Data.cancel hf hg (a := B.v)
  apply Data.cancel ((continuous_id'.sub continuous_const).mul hf)
    ((continuous_id'.sub continuous_const).mul hg) (a := B.u)
  intro t
  have hh := P.cross t
  rw [he,Layout.U] at hh
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination -hh

end Project

end
end SPR.N8.Five
