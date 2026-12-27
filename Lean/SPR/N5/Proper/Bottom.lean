import SPR.N5.Proper.Weights

/-!
# Lower edges in the first even root band

Split the only adverse term in half. The lower even edge pays for one
half by the fixed product, and the lower odd edge pays for the other
by interpolation at 1. This comparison avoids any division by t - p.
-/

namespace SPR.N5.Proper.Frame

noncomputable section

variable (K : Frame) {t : ℝ}

private theorem firstHalf (hp : K.p ≤ t) (ht : t ≤ 1) :
    K.R * (1 - t) * (K.x - t) ≤ 2 * t * (K.D - t) := by
  have h₁ : K.A * (K.x - K.p) ≤ K.p * (K.z - K.p) := by
    linarith only [K.fixed, mul_le_mul_of_nonneg_left (K.pl.le.trans K.ha) K.hp.le]
  have hw := sub_nonneg.mpr K.pl.le
  have hD := sub_pos.mpr (K.high.trans K.gap)
  have h₂ : K.R * (1 - K.p) * (K.x - K.p) ≤ 2 * K.p * (K.D - 1) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr K.zp)
    linarith only [mul_le_mul_of_nonneg_right K.ceiling (sub_nonneg.mpr K.xp.le),
      mul_le_mul_of_nonneg_right h₁ hD.le]
  refine le_trans ?_ (h₂.trans ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) K.rpos.le)
      (by linarith) (sub_nonneg.mpr (ht.trans K.x1.le)) (mul_nonneg K.rpos.le hw)
  · exact mul_le_mul (by linarith) (by linarith) hD.le (by linarith only [hp, K.hp])

private theorem secondHalf (hp : K.p ≤ t) (ht : t ≤ 1) :
    K.B * K.R * (K.x - t) * (t - K.p) * (K.z - t) ≤ 2 * K.A * t * (K.h - t) * (K.q - t) := by
  have hu := K.hp.trans_le hp
  have h₁ : (t - K.p) * (K.z - t) ≤ t * (1 - K.p) * (K.z - K.p) := by
    exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_right ht K.hp.le])
      (by linarith) (sub_nonneg.mpr (ht.trans K.z1.le))
      (mul_nonneg hu.le (sub_nonneg.mpr K.pl.le))
  have h₂ : K.R * (t - K.p) * (K.z - t) ≤ 2 * K.A * t * (K.D - 1) := by
    linarith only [mul_le_mul_of_nonneg_right K.ceiling hu.le,
      mul_le_mul_of_nonneg_left h₁ K.rpos.le]
  have h₃ : K.θ * (K.x - t) ≤ K.h - t := by
    unfold h
    linarith only [mul_nonneg (show 0 ≤ 1 - K.θ by linarith only [K.half]) (sub_nonneg.mpr ht)]
  have hq : 1 < K.q := by
    linarith only [K.odd, K.hc, K.z1, mul_le_mul_of_nonneg_right K.hb (add_pos K.xc K.zz).le]
  have hx := sub_nonneg.mpr (ht.trans K.x1.le)
  have h₄ : K.B * (K.D - 1) * (K.x - t) ≤ (K.h - t) * (K.q - t) := by
    rw [K.first, mul_right_comm]
    exact mul_le_mul h₃ (by linarith) (sub_nonneg.mpr hq.le)
      (sub_nonneg.mpr (ht.trans K.high.le))
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg K.bb.le hx),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg K.aa.le hu.le)]

/-- The lower-lower corner, in the only band where both terms can compete. -/
theorem bottomCorner (hp : K.p ≤ t) (ht : t ≤ 1) :
    0 ≤ K.B * K.P t * ((t - K.p) * (t - K.z)) + K.A * t * (K.h - t) * ((t - 1) * (t - K.q)) := by
  have h₁ := mul_le_mul_of_nonneg_right (K.firstHalf hp ht)
    (mul_nonneg (mul_nonneg K.bb.le (sub_nonneg.mpr hp))
      (sub_nonneg.mpr (ht.trans K.z1.le)))
  have h₂ := mul_le_mul_of_nonneg_right (K.secondHalf hp ht) (sub_nonneg.mpr ht)
  unfold P
  linarith only [h₁, h₂]

end
end SPR.N5.Proper.Frame
