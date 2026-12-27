import SPR.N5.Proper.Data

/-!
# The leading adjustment of the quartic interpolant

Two lower bounds on the same weight control the two contact quadratics.
The upper bound at the remaining lower corner uses the fixed product.
-/

namespace SPR.N5.Proper.Frame

noncomputable section

variable (K : Frame)

private theorem numerator :
    (K.A - 1) * (K.z - 1) + K.A * (K.z - K.x) - (1 - K.p) ≤
      2 * (K.A * (K.z - K.h) - K.θ * (K.z - K.p)) := by
  have h₁ := mul_le_mul_of_nonneg_right K.half (sub_nonneg.mpr K.x1.le)
  have h₂ := mul_le_mul_of_nonneg_right K.half (sub_nonneg.mpr K.zp.le)
  unfold h
  linarith only [mul_le_mul_of_nonneg_left h₁ K.aa.le, h₂]

/-- A lower bound that remains strictly positive even when A = 1. -/
theorem spread : K.z - K.c ≤ 2 * K.R * (K.z - K.p) := by
  have hz := sub_pos.mpr K.z1
  have hx := sub_pos.mpr K.xz
  have ha := sub_nonneg.mpr K.ha
  have h₁ : (K.z - K.x) * (K.z - 1) ≤
      2 * K.z * (K.A * (K.z - K.h) - K.θ * (K.z - K.p)) := by
    linarith only [mul_le_mul_of_nonneg_left K.numerator K.zz.le, K.bottom,
      mul_nonneg ha (mul_nonneg K.zz.le hz.le), mul_nonneg ha (mul_nonneg K.zz.le hx.le)]
  apply le_of_mul_le_mul_right _ (mul_pos hx hz)
  linarith only [K.r_eq, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr K.cz.le)]

theorem rpos : 0 < K.R := by
  have h₁ := (sub_pos.mpr K.cz).trans_le K.spread
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h₁ (sub_nonneg.mpr K.zp.le))
    (by norm_num)

/-- Strict positivity of the worst spectral coefficient at infinity. -/
theorem excess : K.A - 1 < K.R := by
  rcases K.ha.eq_or_lt with h | h
  · simpa only [← h, sub_self] using K.rpos
  have hx := sub_pos.mpr K.xz
  have ha := sub_pos.mpr h
  have h₁ : (K.A - 1) * K.z ≤ K.A * (K.z - K.h) - K.θ * (K.z - K.p) := by
    linarith only [K.numerator, K.even, mul_nonneg ha.le hx.le]
  have h₂ : (K.z - 1) * (K.z - K.p) < K.z^2 :=
    (mul_lt_mul_of_pos_right (sub_lt_self K.z zero_lt_one) (sub_pos.mpr K.zp)).trans_le
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (sub_le_self _ K.hp.le) K.zz.le)
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos hx
    (sub_pos.mpr K.z1)) (sub_pos.mpr K.zp)).le
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (sub_nonneg.mpr K.cz.le) K.zz.le)
  linarith only [K.r_eq, h₃, mul_lt_mul_of_pos_left h₂ (mul_pos ha hx),
    mul_nonneg (sub_nonneg.mpr K.cx) (mul_nonneg ha.le (sq_nonneg K.z))]

/-- Half of the correction can be paid for by each term at the fourth corner. -/
theorem ceiling : K.R * (1 - K.p) * (K.z - K.p) ≤ 2 * K.A * (K.D - 1) := by
  have hz := sub_pos.mpr K.z1
  have hx := sub_pos.mpr K.xz
  have hw := sub_pos.mpr K.pl
  have h₁ : K.A * (K.z - K.h) - K.θ * (K.z - K.p) ≤ K.A * (K.z - 1) := by
    linarith only [mul_le_mul_of_nonneg_left K.high.le K.aa.le,
      mul_pos K.weight (sub_pos.mpr K.zp)]
  have h₂ : (K.z - K.c) * K.z * (1 - K.p) ≤ (K.z - 1) * (K.z - K.x) := by
    linarith only [mul_le_mul_of_nonneg_left K.bottom (sub_nonneg.mpr K.cz.le),
      mul_pos (sub_pos.mpr K.hc) hx]
  apply le_of_mul_le_mul_right _ (mul_pos hx hz)
  linarith only [congrArg (fun y : ℝ ↦ y * (1 - K.p)) K.r_eq,
    mul_le_mul_of_nonneg_left h₁ (mul_pos (mul_pos (sub_pos.mpr K.cz) K.zz) hw).le,
    mul_le_mul_of_nonneg_right h₂ (mul_pos K.aa hz).le,
    mul_le_mul_of_nonneg_right K.large (mul_pos (mul_pos K.aa hx) hz).le]

end
end SPR.N5.Proper.Frame
