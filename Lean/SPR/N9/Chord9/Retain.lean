import SPR.N9.Chord9.Band

/-!
# Preserve the dependence between the first weak root and the pole

A pole moved to its upper bound cannot keep the first weak root at its
original lower estimate. Transport that estimate along the same line.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

variable (M : Face)

/-- Value of the lower affine bound on r at the new pole. -/
def proxy := a M + A M * (stop M - a M)

theorem proxy_pos : 0 < proxy M :=
  add_pos_of_nonneg_of_pos M.init (mul_pos (Ap M)
    (sub_pos.mpr ((ab M).trans ((bc M).trans (stop_gt M)))))

theorem proxy_lt : proxy M < stop M := by
  have h := sub_pos.mpr ((ab M).trans ((bc M).trans (stop_gt M)))
  unfold proxy
  linarith only [mul_lt_of_lt_one_left h (A_lt M)]

theorem line_shift :
    (u M - r M) * (u M - stop M) < (u M - proxy M) * (u M - c M) := by
  have ha := (ab M).trans ((bc M).trans ((cP M).trans (Pu M)))
  have hs := (stop_le M).trans_lt (Pu M)
  unfold proxy
  linarith only [mul_lt_mul_of_pos_right (below M) (sub_pos.mpr hs),
    mul_pos (mul_pos (sub_pos.mpr (stop_gt M)) (sub_pos.mpr ha)) (sub_pos.mpr (A_lt M))]

/-- Compare the two low factors together. The endpoint case C = P is retained. -/
theorem joint_shift :
    (u M - r M) * (u M - R M) * (s M * (P M - stop M)) <
      (s M - proxy M) * (P M - R M) * (u M * (u M - c M)) := by
  have hu : 0 < u M := tp M 2 (by decide)
  have hs := hu.trans (us M)
  have hc := sub_pos.mpr ((cP M).trans (Pu M))
  have h₁ := sub_pos.mpr ((rc M).trans ((cP M).trans (Pu M)))
  have h₂ := sub_pos.mpr (E M).rs
  have hx : (u M - R M) * (P M - stop M) ≤ (u M - stop M) * (P M - R M) := by
    linarith only [mul_nonneg (sub_nonneg.mpr (stop_ge M)) (sub_nonneg.mpr (Pu M).le)]
  have hy : (u M - proxy M) * s M < (s M - proxy M) * u M := by
    linarith only [mul_pos (proxy_pos M) (sub_pos.mpr (us M))]
  linarith only [mul_le_mul_of_nonneg_left hx (mul_pos h₁ hs).le,
    mul_lt_mul_of_pos_right (line_shift M) (mul_pos h₂ hs),
    mul_lt_mul_of_pos_right hy (mul_pos h₂ hc)]

end SPR.N9.Chord9.Free
end
