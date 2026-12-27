import SPR.N5.FixedFirst.Terminal

/-!
# Three tangent corner tests on the normalized rectangle

The signed odd coordinate is sheared by J times the even value.
At the upper even edge the gain is therefore A * J.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

/-- The even numerator in the sheared coordinates. -/
def P (t : ℝ) := (t - K.x) * ((K.R + 1) * t - K.R - K.δ) - K.v * (1 - K.τ) * t

def F (t : ℝ) := (t - K.p) * (t - K.z)
def E (t : ℝ) := (t - 1) * (t - K.x)
def O (t : ℝ) := (t - 1) * (K.b * t - K.b * K.q)
def V (t : ℝ) := (t - K.x) * (t - K.z)

/-- The corner at squared frequency one. -/
theorem firstCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.P t * K.E t + t * (K.h - t) * (K.O t - K.J * K.A * K.E t) := by
  have h₁ := mul_nonneg (sq_nonneg (t - 1)) (add_nonneg
    (add_nonneg (mul_nonneg (add_nonneg K.R_pos.le K.dh) (sq_nonneg (t - K.x)))
      (mul_nonneg (sub_nonneg.mpr K.δ_y) (sq_nonneg t)))
    (mul_nonneg (sub_nonneg.mpr K.first) ht))
  have h₂ := K.matched
  unfold P E O h
  rw [← K.m_eq]
  unfold v u L j at h₂
  unfold v u
  unfold y j at h₁
  linear_combination h₁ + t * (K.x - t) * (t - 1) * h₂

/-- The second tangent is controlled by δ ≤ τ L. -/
theorem middleCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.P t * K.E t + t * (K.h - t) * K.V t := by
  have h₁ := mul_nonneg (sq_nonneg (t - K.x)) (add_nonneg
    (add_nonneg (mul_nonneg K.R_pos.le (sq_nonneg (t - 1)))
      (mul_nonneg (sub_nonneg.mpr K.δ_l) ht)) K.dh)
  unfold P E V h v u
  unfold L at h₁
  linear_combination h₁

set_option maxHeartbeats 950000 in
-- Two coefficient identities extract the double zero before comparing the remaining quadratic.
/-- The last contact permits either sign of the residual Δ. -/
theorem lastCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.P t * K.F t + K.A * t * (K.h - t) * K.V t := by
  have h₁ := mul_nonneg (mul_nonneg K.zp.le (sq_nonneg (t - K.z))) (K.terminal ht)
  have h₂ := K.R_eq
  have h₃ := K.delta_eq
  apply nonneg_of_mul_nonneg_right _ (mul_pos K.zp K.hD)
  unfold P F V
  unfold f at h₁
  unfold T e D at h₁ h₃
  unfold C at h₁
  unfold D L at h₂
  unfold v D
  have hh : K.h = 1 + K.τ * (K.x - 1) := rfl
  rw [hh] at h₁ h₂ ⊢
  linear_combination h₁ + t * (K.p - t) * (K.z - t) * (K.x - K.z) * h₂ -
    (t - K.z)^2 * (t - K.p) * h₃

end
end SPR.N5.FixedFirst.Frame
