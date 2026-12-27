import SPR.N8.Tilt11.Cubic

/-!
# The uniform one - sixteenth error estimate
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem normalized {x : ℝ} (hx : 2 * x = 1 - D.L) :
    D.M ≤ R.n * (x ^ 2 / (1 + x) + x / 4) := by
  have hn := D.H.np
  have he := sub_pos.mpr D.gap_pos
  have h₁ : R.n - R.i < R.n * x := by
    have ha := D.L_small
    field_simp at ha
    linarith only [ha, congrArg (R.n * ·) hx]
  have xp := pos_of_mul_pos_right (he.trans h₁) hn.le
  have h₂ : R.κ / 2 ≤ R.n * (x / 4) := by
    unfold L at hx
    field_simp at hx
    apply le_of_mul_le_mul_left _ hn
    linarith only [hx, D.κ_early]
  rw [mul_add]
  refine D.M_square.trans (add_le_add ?_ h₂)
  field_simp
  linarith only [mul_pos (sub_pos.mpr h₁)
    (show 0 < R.n - R.i + R.n * x + x * (R.n - R.i) by positivity)]

theorem sixteenth : 16 * D.ε * R.q ≤ R.n := by
  let x := (1 - D.L) / 2
  have he : 2 * x = 1 - D.L := by unfold x; ring
  have hx : 0 ≤ x := by
    linarith only [he, D.L_small, div_pos (sub_pos.mpr D.gap_pos) D.H.np]
  have hh := cubic hx (by linarith only [he, D.Lp])
  rw [show 1 - 2 * x = D.L by linarith only [he]] at hh
  rw [ε, mul_assoc, div_mul_cancel₀ _ D.H.qp.ne']
  linarith only [mul_le_mul_of_nonneg_right (D.normalized he) D.Lp.le,
    mul_le_mul_of_nonneg_left hh D.H.np.le]

theorem e16 : 16 * D.ε < 1 := by
  apply lt_of_mul_lt_mul_right _ D.H.qp.le
  linarith only [D.sixteenth, D.H.nq]

end Tilt

end
end SPR.N8.Tail33
