import SPR.N5.FixedFourth.Payments

/-!
# The three contacts of the transformed rectangle

The quadratic quotients are nonnegative by direct decompositions.
The last one uses pz ≤ x, which allows a moving constant term.
-/

namespace SPR.N5.FixedFourth.Band

noncomputable section

variable (K : Band)

/-- The transformed even numerator. -/
def P (t : ℝ) :=
  (t - K.x) * ((K.R + 1) * t - K.R - K.δ) - K.v * (1 - K.τ) * t

/-- Lower and upper even edges. -/
def F (t : ℝ) := (t - K.p) * (t - K.z)
def E (t : ℝ) := (t - 1) * (t - K.x)

/-- Lower odd edge in the original units up to a positive multiplier. -/
def O (t : ℝ) := (t - 1) * ((K.j + K.J) * t - (K.m + K.J * K.x))

def V (t : ℝ) := (t - K.x) * (t - K.z)

def Δ := (K.x / K.z - K.p) * K.R₀ + (K.x - K.p) * K.τ * K.d

theorem delta_nonneg : 0 ≤ K.Δ := by
  have hh := (le_div_iff₀ K.z_pos).mpr K.prod
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hh) K.R₀_pos.le)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr K.px.le) K.wt.le) K.hd)

theorem delta_eq : K.z * K.Δ = K.x * (K.R + K.δ) - K.z * K.p * K.R := by
  unfold Δ R δ L
  have hz := K.z_pos
  field_simp
  ring

theorem delta_le : (K.z - K.p) * K.Δ ≤ (K.x - K.p) * (K.h - K.p) := by
  have h₁ : (K.z - K.p) * K.R₀ ≤ K.z := by
    linarith only [K.R₀_eq, mul_le_mul_of_nonneg_left K.factor_le K.z_pos.le]
  have h₂ : (K.z - K.p) * ((K.x / K.z - K.p) * K.R₀) ≤ K.x - K.p * K.z := by
    have h₃ := mul_le_mul_of_nonneg_left h₁
      (sub_nonneg.mpr ((le_div_iff₀ K.z_pos).mpr K.prod))
    linarith only [h₃, div_mul_cancel₀ K.x K.z_pos.ne']
  have h₃ := mul_le_mul_of_nonneg_left K.d_last
    (mul_pos (sub_pos.mpr K.px) K.wt).le
  unfold Δ h
  linarith only [h₂, h₃, mul_lt_mul_of_pos_left K.room K.hp]

/-- Upper even, lower odd. Subtracting J times the even value is exact here. -/
theorem firstCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.P t * K.E t + t * (K.h - t) * (K.O t - K.J * K.E t) := by
  have h₁ := mul_nonneg (sq_nonneg (t - 1)) (add_nonneg
    (add_nonneg (mul_nonneg (add_nonneg K.R_pos.le K.dh) (sq_nonneg (t - K.x)))
      (mul_nonneg (sub_nonneg.mpr K.δ_y) (sq_nonneg t)))
    (mul_nonneg (sub_nonneg.mpr K.first) ht))
  have h₂ := K.matched
  unfold P E O h
  unfold v u L at h₂
  unfold v u
  unfold y at h₁
  linear_combination h₁ + t * (K.x - t) * (t - 1) * h₂

/-- Upper even, upper odd. The middle contact costs exactly δ. -/
theorem middleCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.P t * K.E t + t * (K.h - t) * K.V t := by
  have h₁ := mul_nonneg (sq_nonneg (t - K.x)) (add_nonneg
    (add_nonneg (mul_nonneg K.R_pos.le (sq_nonneg (t - 1)))
      (mul_nonneg (sub_nonneg.mpr K.δ_l) ht)) K.dh)
  unfold P E V h v u
  unfold L at h₁
  linear_combination h₁

private theorem last_quad {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (K.z - K.p) * (K.R * (t - K.p) - K.Δ) * (t - K.p) + (K.x - K.p) * (K.h - K.p) * t := by
  linarith only [mul_nonneg (mul_pos (sub_pos.mpr K.pz) K.R_pos).le (sq_nonneg (t - K.p)),
    mul_le_mul_of_nonneg_right K.delta_le ht,
    mul_nonneg (mul_pos (sub_pos.mpr K.pz) K.hp).le K.delta_nonneg]

set_option maxHeartbeats 800000 in
-- The double-root identity uses two coefficient identities in degree six.
/-- Lower even, upper odd. -/
theorem lastCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.P t * K.F t + t * (K.h - t) * K.V t := by
  have h₁ := mul_nonneg (mul_nonneg K.z_pos.le (sq_nonneg (t - K.z))) (K.last_quad ht)
  have h₂ := K.R_eq
  apply nonneg_of_mul_nonneg_right _ (mul_pos K.z_pos (sub_pos.mpr K.pz))
  unfold P F V
  unfold L at h₂
  unfold v
  have hh : K.h = 1 + K.τ * (K.x - 1) := rfl
  rw [hh] at h₁ h₂ ⊢
  linear_combination h₁ + t * (K.p - t) * (K.z - t) * (K.x - K.z) * h₂ -
    (K.z - K.p) * (t - K.z)^2 * (t - K.p) * K.delta_eq

end
end SPR.N5.FixedFourth.Band
