import SPR.N8.Tilt11.SmallU
import SPR.N8.Tilt11.Sixteenth

/-!
# The two error factors at the seventh contact
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem wq : R.w * R.q = R.C + R.w := by
  have h := D.H.Cw
  unfold Frame.Q Frame.z at h
  linarith only [h]

theorem fourteenth (hc : R.C ≤ 4 / 5) : 14 * D.ε ≤ R.w * (2 - R.w) := by
  apply le_of_mul_le_mul_right _ D.H.qp
  rw [ε, mul_assoc (14:ℝ), div_mul_cancel₀ _ D.H.qp.ne']
  have hh : R.w * R.q ≤ 2 := by linarith only [D.wq, hc, D.H.w1]
  linarith only [D.short_share hc, D.wq, mul_le_mul_of_nonneg_left hh D.H.wp.le]

theorem long_loss : 13 / 16 ≤ 1 - (2 + R.δ / R.n) * D.ε := by
  have hn := D.H.np
  have h : (2 * R.n + R.δ) * D.ε ≤ 3 * R.n / 16 := by
    linarith only [D.sixteenth, mul_lt_mul_of_pos_right D.H.nq D.ep,
      mul_lt_mul_of_pos_right D.H.dq D.ep]
  field_simp
  linarith only [h]

theorem short_loss (hc : R.C ≤ 4 / 5) :
    (14 - 4 * (R.w * (2 - R.w))) / 14 ≤ 1 - (2 + R.δ / R.n) * D.ε := by
  have hh : R.δ / R.n ≤ 2 := (div_le_iff₀ D.H.np).mpr (by
    linarith only [hc, R.δ_eq, D.H.n1])
  linarith only [mul_le_mul_of_nonneg_right hh D.ep.le, D.fourteenth hc]

end Tilt

end
end SPR.N8.Tail33
