import SPR.N5.FixedFirst.Parameters

/-!
# Two bounds at interpolation weight one half

The leading surplus and the terminal linear term jointly pay the
residual. Each inequality is affine in the interpolation weight when
the correction is zero. We clear the single positive scale 2L.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

/-- Unscaled weights for the last contact, evaluated at the half endpoint. -/
def halfF := K.A * K.C * (2 * K.w + K.u) * K.L
def halfT := 2 * K.L * (K.z + K.e * K.p) - K.z * (K.A * K.u + K.D)
def halfΔ := 2 * K.L * (K.r - K.e * K.p^2) + (K.p * K.z - K.x) * (K.A * K.u + K.D)

private def U := K.u^3 + 4 * K.u^2 * K.w + 5 * K.u * K.w^2 + 2 * K.w^3

private theorem U_pos : 0 < K.U := by
  have := K.hu
  have := K.hw
  unfold U
  positivity

set_option maxHeartbeats 800000 in
-- Collecting coefficients in the gain e and the gap g leaves two quadratic forms.
/-- Bound used above twice the small even root. -/
theorem half_far : K.halfΔ ≤ K.halfF + K.p * K.halfT := by
  have hu := K.hu
  have hw := K.hw
  have hg := K.hg
  have hp := K.hp
  have he := K.he
  have h₀ := K.U_pos
  have h₁ : 0 ≤ K.x^2 - K.p * K.u := by
    have h := mul_le_mul_of_nonneg_right K.pl.le K.hu.le
    rw [show K.x = K.u + 1 by unfold u; ring]
    linarith only [h, hu, sq_nonneg K.u]
  have h₂ : 0 ≤ 6 * K.p^2 - 6 * K.p + 2 := by linarith only [sq_nonneg (2 * K.p - 1)]
  apply sub_nonneg.mp
  rw [show K.halfF + K.p * K.halfT - K.halfΔ =
    K.U + K.g * (K.x^2 - K.p * K.u) + 2 * K.p * K.g^2 +
    K.e * (2 * K.u^3 + 7 * K.w * K.u^2 + (4 * K.p^2 + 7 * K.w^2) * K.u +
      6 * K.p^2 * K.w + 2 * K.p^2 + 2 * K.w^2) +
    K.e * K.g * (K.u^2 + K.w * K.u + 6 * K.p^2 + 4 * K.p) +
    K.e^2 * (K.u^3 + 3 * K.w * K.u^2 + (6 * K.p^2 - 6 * K.p + 2) * K.u + 12 * K.p^2) by
      unfold halfF halfT halfΔ U r g C L D w e u
      ring]
  positivity

set_option maxHeartbeats 800000 in
-- The second expansion has a mixed gain-gap term and a separate quadratic gain term.
/-- Bound used between the small even root and twice that root. -/
theorem half_near : K.halfΔ ≤ 2 * K.halfF := by
  have hu := K.hu
  have hw := K.hw
  have hg := K.hg
  have hp := K.hp
  have he := K.he
  have h₀ := K.U_pos
  have hc := K.hC
  have h₁ : 0 ≤ 6 * K.p^2 - 5 * K.p * K.x + 2 * K.x^2 + K.p := by
    linarith only [sq_nonneg (2 * K.p - K.x), sq_nonneg K.p, sq_nonneg K.x, hp]
  have h₂ : 0 ≤ 3 * K.p^2 - 3 * K.p * K.x + K.x^2 := by
    linarith only [sq_nonneg (2 * K.p - K.x), sq_nonneg K.x]
  apply sub_nonneg.mp
  rw [show 2 * K.halfF - K.halfΔ =
    2 * K.U + K.g * K.C * (2 * K.u + 3 * K.w) + K.p * K.g^2 +
    K.e * (4 * K.u^3 + (14 * K.w + 2) * K.u^2 + (16 * K.w^2 + 4 * K.w) * K.u +
      6 * K.w^3 + 2 * K.w^2) +
    K.e * K.g * (6 * K.p^2 - 5 * K.p * K.x + 2 * K.x^2 + K.p) +
    2 * K.e^2 * (K.u + 2) * (3 * K.p^2 - 3 * K.p * K.x + K.x^2) by
      unfold halfF halfΔ U r g C L D w e u
      ring]
  positivity

end
end SPR.N5.FixedFirst.Frame
