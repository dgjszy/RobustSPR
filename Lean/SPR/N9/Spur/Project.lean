import SPR.N9.Spur.First

/-!
# A second quartic after the two intercepts have been separated
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Project

variable {B : Data} {I : Interp B} (P : Project I)

def N (t : ℝ) := (t * (t - I.β)) * P.W t + I.ζ * (((t + I.ρ) * (t - I.Ω)) * B.R B.L t)

theorem cross (t : ℝ) : B.V t * P.N t =
    B.U t * ((t * (t - I.β)) * B.Q₀ t + I.ζ * ((t + I.ρ) * (t - I.Ω)) * P.W t) := by
  have h := P.one t
  have k := P.two t
  unfold Interp.A at h
  unfold Interp.A₁ at k
  unfold N
  unfold Layout.T at h
  unfold core at k
  linear_combination I.ζ * ((t + I.ρ) * (t - I.Ω)) * h - (t * (t - I.β)) * k

theorem cut : ∃ C, Form 4 (1 + I.ζ) C ∧ (∀ t, P.N t = B.U t * C t) ∧
    ∀ t, (t * (t - I.β)) * B.Q₀ t + I.ζ * ((t + I.ρ) * (t - I.Ω)) * P.W t = B.V t * C t := by
  have fβ : Form 2 1 (fun t => t * (t - I.β)) := by
    simpa using (Form.linear 0).mul (Form.linear I.β)
  have fΩ : Form 2 1 (fun t => (t + I.ρ) * (t - I.Ω)) := by
    simpa using (Form.linear (-I.ρ)).mul (Form.linear I.Ω)
  have h : Form 6 (1 + I.ζ) P.N := by
    simpa only [mul_one] using! (fβ.mul P.form).add
      ((fΩ.mul B.Rform).times I.ζ)
  have hz {t : ℝ} (ht : t < B.x) (hu : B.U t = 0) : P.N t = 0 :=
    (mul_eq_zero.mp ((P.cross t).trans (by rw [hu,zero_mul]))).resolve_left
      (B.Vearly ht).ne'
  obtain ⟨C,hc,he⟩ := Form.pair (n := 4) h (hz B.ux (by simp [Layout.U]))
    (hz B.vx (by simp [Layout.U])) B.uv
  refine ⟨C,hc,he,?_⟩
  have hf := ((fβ.mul B.qform).add
    ((fΩ.times I.ζ).mul P.form)).continuous
  have hg := (B.Vform.mul hc).continuous
  apply Five.Data.cancel hf hg (a := B.v)
  apply Five.Data.cancel ((continuous_id'.sub continuous_const).mul hf)
    ((continuous_id'.sub continuous_const).mul hg) (a := B.u)
  intro t
  have hh := P.cross t
  rw [he,Layout.U] at hh
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination -hh

end Project


end
end SPR.N9.Spur

