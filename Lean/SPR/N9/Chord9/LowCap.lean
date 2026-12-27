import SPR.N9.Chord9.Improve
import SPR.N9.Secant.Close

/-!
# Compare the third position with the fixed-side intercept

Either denominator root may be used. The correction remembers which one
came from the second weak root, even in the exchanged inequality.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

variable (M : Face)
abbrev c := w M 2
abbrev e := (H M).ρ
abbrev R := (E M).ρ
abbrev P := (E M).π

theorem rc : r M < c M := M.wm 1 2 (by decide) (by decide) (by decide)
theorem cP : c M < P M := Secant.cc M
theorem eP : e M < P M := (tracks M).low
theorem Pu : P M < u M := (middle M).1
theorem Ru : R M < u M := (E M).rs.trans (Pu M)
theorem uz : u M < z M := (us M).trans (sz M)

/-- Remove the normalizing length in (1919). -/
theorem fixed :
    (z M - r M) * (z M - P M) < inverseMax M * z M * (z M - c M) := by
  have hp : 0 < z M := (E M).ip
  have hc := sub_pos.mpr ((cP M).trans ((Pu M).trans (uz M)))
  have hh := (lt_of_le_of_lt (le_max_left _ _) (Secant.low M).edge).trans (Secant.strict M)
  change (1 - r M / z M) * ((1 - P M / z M) / (1 - c M / z M)) < inverseMax M at hh
  have hi (a : ℝ) : 1 - a / z M = (z M - a) / z M := by
    rw [sub_div,div_self hp.ne']
  rw [hi,hi,hi,div_div_div_cancel_right₀ hp.ne',div_mul_div_comm,
    div_lt_iff₀ (mul_pos hp hc),← mul_assoc] at hh
  exact hh

theorem compare_low {d : ℝ} (hd : d < P M) :
    (u M - r M) * (u M - P M) * (z M - d) <
      inverseMax M * u M * (u M - d) * (z M - c M) := by
  have hr : 0 < r M := M.wp 1 (by decide) (by decide)
  have hu := uz M
  have ha : (u M - r M) * z M < (z M - r M) * u M := by
    linarith only [mul_pos hr (sub_pos.mpr hu)]
  have hb : (u M - P M) * (z M - d) < (z M - P M) * (u M - d) := by
    linarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hu)]
  have h₀ : 0 < u M := tp M 2 (by decide)
  have h₁ := sub_pos.mpr (hd.trans (Pu M))
  have h₂ := sub_pos.mpr ((rc M).trans ((cP M).trans ((Pu M).trans hu)))
  have h₃ := mul_pos (sub_pos.mpr (Pu M)) (sub_pos.mpr ((hd.trans (Pu M)).trans hu))
  have h₄ := mul_lt_mul ha hb.le h₃ (mul_pos h₂ h₀).le
  apply lt_of_mul_lt_mul_left _ (E M).ip.le
  change z M * _ < z M * _
  linarith only [h₄,mul_lt_mul_of_pos_right (fixed M) (mul_pos h₀ h₁)]

end SPR.N9.Chord9.Free
end
