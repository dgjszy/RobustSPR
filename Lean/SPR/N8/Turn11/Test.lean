import SPR.N8.Turn11.Ends
import SPR.N8.Turn11.Scale

/-!
# Preservation of both terminal signs
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem trial_p : D.trial.J R.p < D.intercept - R.p := by
  have hp := mul_pos (div_pos (one_pos.trans D.up) D.H.βp)
    (one_pos.trans (D.H.f_gt D.H.Apt))
  have h := mul_lt_mul_of_pos_left (D.H.last_p le_rfl) hp
  rw [D.trial_eq, div_lt_iff₀ D.divisor_pos, D.H.atLast _ (.inl rfl)]
  unfold Frame.χ
  have hh := D.factor_p
  unfold Frame.χ at hh
  linarith only [h, hh]

theorem trial_q : D.intercept - R.q < D.trial.J R.q := by
  have hp := mul_pos (div_pos (one_pos.trans D.uq) D.H.βp) D.H.fq
  have h := mul_lt_mul_of_pos_left D.H.last_q hp
  rw [D.trial_eq, lt_div_iff₀ D.divisor_pos, D.H.atLast _ (.inr rfl)]
  have hh := D.factor_q
  unfold Frame.χ at hh ⊢
  linarith only [h, hh]

/-- The same physical poles, with the adjusted comparison line. -/
def test : Test R := D.trial.toTest D.H D.intercept D.trial_p D.trial_q

theorem test_eq (t : ℝ) : D.test.J t = R.line t / D.divisor := D.trial_eq t

theorem test_e : D.test.e = D.intercept := rfl

end Tilt

end
end SPR.N8.Tail33
