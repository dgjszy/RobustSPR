import SPR.N8.Turn11.Line

/-!
# The exact reading at q and one - sided reading at p
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem turn_pay : R.U R.q - R.U R.p ≤ (R.q - R.p) * D.turn := by
  have h : D.slope R.p ≤ D.turn := le_max_right _ _
  rw [slope, div_le_iff₀ (sub_pos.mpr D.H.pq), mul_comm] at h
  exact h

theorem line_p : D.scale * (R.p - D.intercept) ≤ R.U R.p * (R.p - R.γ) := by
  have h := congrArg (· * (R.p - R.γ)) D.fraction_eq
  have he : D.scale = R.U R.q + (R.p - R.γ) * D.turn := rfl
  unfold intercept
  linarith only [h, congrArg (· * (R.p - R.γ)) he,
    mul_le_mul_of_nonneg_right D.turn_pay (sub_pos.mpr D.H.γpt).le]

theorem line_q : D.scale * (R.q - D.intercept) = R.U R.q * (R.q - R.γ) := by
  have he : D.scale = R.U R.q + (R.p - R.γ) * D.turn := rfl
  unfold intercept
  linarith only [congrArg (· * (R.p - R.γ)) D.fraction_eq,
    congrArg (· * (R.q - R.γ)) he]

def divisor := D.scale / R.β * R.f R.q

theorem divisor_pos : 0 < D.divisor :=
  mul_pos (div_pos D.scale_pos D.H.βp) D.H.fq

def trial := D.H.plain D.divisor D.divisor_pos

theorem trial_eq (t : ℝ) : D.trial.J t = R.line t / D.divisor := D.H.plain_eq _ _ _

theorem factor_p :
    D.divisor * (R.p - D.intercept) ≤ R.χ R.p * R.f R.p * (R.p - R.γ) := by
  have hp := sub_pos.mpr D.H.γpt
  have h := mul_le_mul D.line_p (D.H.f_antitone D.H.Apt D.H.pq).le D.H.fq.le
    (mul_pos (one_pos.trans D.up) hp).le
  rw [divisor, Frame.χ]
  convert div_le_div_of_nonneg_right h D.H.βp.le using 1 <;> ring

theorem factor_q :
    D.divisor * (R.q - D.intercept) = R.χ R.q * R.f R.q * (R.q - R.γ) := by
  rw [divisor, Frame.χ]
  convert congrArg (· / R.β * R.f R.q) D.line_q using 1 <;> ring

end Tilt

end
end SPR.N8.Tail33
