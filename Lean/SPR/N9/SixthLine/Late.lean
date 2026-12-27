import SPR.N9.SixthLine.Cap

/-!
# Moving the last test without restoring either terminal location

Use an upper bound on q-j and a lower bound on the geometric mean of
the final two gaps. Both can be chosen using only the six observations.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Terminal Terminal.Frame
variable (M : Layout) {w B : ℝ}

/-- Use bounds on both terminal positions, including equality in the input
square comparisons. B is an upper estimate, not an observed distance. -/
theorem short_before (hw : 0 < w) (hr : w ^ 2 ≤ M.lengthH * M.lengthM)
    (hb : 0 ≤ B) (he : (M.D.w 7 - M.first.t) * (M.D.w 7 - M.five.t) ≤ B ^ 2) :
    M.D.w 7 < M.D.w 7 + 2 * w ^ 2 / (B - w) ∧
      M.D.w 7 + 2 * w ^ 2 / (B - w) < M.seven.t := by
  have ha := M.terminal_readings
  have hk := ha.keep hw
    (hr.trans (mul_le_mul_of_nonneg_left M.gap_compare.le ha.first_pos.le))
  have hy := M.narrow_tail
  simp only [q, j, z, x, sub_sub_sub_cancel_right] at hy
  have hu := le_of_sq_le_sq (hy.trans_le he).le hb
  have hv := hk.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hu w) ha.left.le)
  have hp : 0 < 2 * w ^ 2 := by positivity
  have hh := pos_of_mul_pos_right (hp.trans hv) ha.left.le
  refine ⟨lt_add_of_pos_right _ (div_pos hp hh), ?_⟩
  linarith only [(div_lt_iff₀ hh).mpr hv]

/-- Fully projected version of the moving test. -/
theorem sixth_late (hg : M.sixthSupport) (hw : 0 < w) (hr : w ^ 2 ≤ M.lengthH * M.lengthM)
    (hb : 0 ≤ B) (he : (M.D.w 7 - M.first.t) * (M.D.w 7 - M.five.t) ≤ B ^ 2) :
    let t := M.D.w 7 + 2 * w ^ 2 / (B - w)
    M.sixthPrice t * M.atV * ((M.D.w 6 - M.five.t) ^ 2 * M.markedSquare (M.D.w 6)) <
    M.atH * t ^ 4 * ((M.five.t - M.fourH.t) ^ 2 * M.markedSquare M.fourH.t) := by
  obtain ⟨ha, hd⟩ := M.short_before hw hr hb he
  exact M.sixth_cost_at hg ha.le hd.le

end
end SPR.N9.FreePin.Layout
