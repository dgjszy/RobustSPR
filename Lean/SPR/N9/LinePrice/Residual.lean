import SPR.N9.LinePrice.Data

/-!
# The common quadratic from both even spectra
-/

namespace SPR.N9.LinePrice

noncomputable section

open Polynomial SPR.N8.Five SPR.N8.Bridge115

namespace Data

variable (D : Data)

def residual (t : ℝ) :=
  (2 * D.R t - D.E t) * D.L t - D.X t * (D.A t * D.A t)

theorem residual_form : Form 6 ((2 * D.u - D.w) * D.k - D.u * D.u) D.residual := by
  simpa only [one_mul, mul_one, residual] using!
    ((((D.R_form.times 2).sub D.width).mul D.quadratic).sub
      (D.weak.mul (D.A_form.mul D.A_form)))

/-- The two ways of cancelling the same lower contacts. -/
structure Reduction where
  B : ℝ → ℝ
  J : ℝ → ℝ
  shape : Form 2 (D.u - D.w) B
  quad : Form 2 ((2 * D.u - D.w) * D.k - D.u * D.u) J
  cut : ∀ t, D.R t - D.E t = D.V t * B t
  left : ∀ t, D.residual t = D.V t ^ 2 * J t
  right : ∀ t, D.E t * J t = D.A t ^ 2 * D.W t - B t ^ 2 * D.L t

theorem reduce : Nonempty D.Reduction := by
  obtain ⟨B, hb, he⟩ := D.cuts
  let f := fun t => D.A t ^ 2 * D.W t - B t ^ 2 * D.L t
  have hf : Continuous f := ((D.A_form.continuous.pow 2).mul D.cont).sub
    ((hb.continuous.pow 2).mul D.quadratic.continuous)
  have identity (t : ℝ) : D.E t * D.residual t = D.V t ^ 2 * f t := by
    have hl : (D.R t - D.E t) ^ 2 = (D.V t * B t) ^ 2 := congrArg (· ^ 2) (he t)
    unfold residual f R V U at *
    linear_combination D.A t ^ 2 * D.spec t - D.L t * hl
  have h₁ := (D.wide _ le_rfl).ne'
  have h₂ := (D.wide _ D.τx.le).ne'
  have hc : Continuous D.V := by unfold V; fun_prop
  obtain ⟨G, hg, eg, hi⟩ := divide D.residual_form D.width.continuous (hc.mul hf) h₁ h₂ D.τx
    (fun t => by rw [identity, sq, mul_assoc]; rfl)
  obtain ⟨J, hj, eq, ej⟩ := divide hg D.width.continuous hf h₁ h₂ D.τx hi
  exact ⟨⟨B, J, hb, hj, he, fun t => by rw [eg, eq, V, sq, ← mul_assoc _ _ (J t)], ej⟩⟩

end Data

end
end SPR.N9.LinePrice
