import SPR.N5.Saturation.Polynomial

/-!
# The unbounded tail after leading cancellation

All inequalities are polynomial. The estimate on the odd edge remains
valid also after it changes sign.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

variable {k t : ℝ}

theorem q_large : K.z ≤ K.q := by
  have hc := zero_lt_one.trans K.hc
  linarith only [K.odd, K.hc, mul_le_mul_of_nonneg_right K.hb (add_pos hc K.zp).le]

theorem tail_pos : 0 ≤ K.tailCost := mul_nonneg K.bp.le
  (add_nonneg (sub_nonneg.mpr K.q_large) K.hw.le)

private theorem upper_aux (ht : K.z ≤ t) :
    K.P t + K.A * K.J * t * (t - K.h) ≤ (K.gainSum + K.b) * (t * (t - K.h)) := by
  have hx := K.xz.le.trans ht
  have hp := K.xp.le.trans hx
  have he : K.E t ≤ t * (t - K.h) := mul_le_mul (sub_le_self _ zero_le_one)
    (sub_le_sub_left K.middle.2.le _) (sub_nonneg.mpr hx) hp
  have hv := mul_nonneg (mul_nonneg K.hv.le
    (show 0 ≤ 1 - K.τ by linarith only [K.half])) hp
  have h₁ := mul_le_mul_of_nonneg_left he K.R_pos.le
  unfold E at h₁
  unfold gainSum P y j
  linarith only [h₁, hv, mul_nonneg K.dh (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left K.middle.2.le hp]

private theorem gap_high (ht : K.z ≤ t) (k : ℝ) :
    t * (t - K.h) * (k - K.z - K.x) ≤ K.E t * (t - K.z) - t * (t - K.h) * (t - k) := by
  have hx := K.xz.le.trans ht
  have he : (t - K.h) * (t - K.x) ≤ K.E t := mul_le_mul_of_nonneg_right
    (sub_le_sub_left K.middle.1.le _) (sub_nonneg.mpr hx)
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht),
    mul_nonneg (sub_nonneg.mpr (K.middle.2.le.trans hx)) (mul_pos K.xp K.zp).le]

private theorem bound_high (hk : K.Window k) (ht : k ≤ t) :
    t * (t - K.h) * (K.A * K.tailCost - K.b * (t - k)) ≤ K.physical k t := by
  have hz := hk.above.le.trans ht
  have hp := hk.pos.le.trans ht
  have hh := K.middle.2.le.trans (K.xz.le.trans hz)
  have h₁ := mul_le_mul_of_nonneg_left (K.gap_high hz k) K.sum_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hk.last (mul_nonneg hp (sub_nonneg.mpr hh))
  have h₃ := mul_le_mul_of_nonneg_left (K.upper_aux hz) (sub_nonneg.mpr ht)
  unfold physical cubic quadratic
  linarith only [h₁, h₂, h₃]

private theorem odd_upper (ht : K.z ≤ t) :
    K.b * K.F t - K.A * K.O t ≤ K.A * (t - 1) * K.tailCost := by
  have hf : 0 ≤ K.F t := mul_nonneg (sub_nonneg.mpr (K.pz.le.trans ht)) (sub_nonneg.mpr ht)
  have h₁ := mul_le_mul_of_nonneg_right K.ha (mul_nonneg K.bp.le hf)
  have h₂ := mul_nonneg (mul_nonneg (mul_pos K.Ap K.bp).le K.hw.le) K.hL.le
  unfold F at h₁
  unfold w L at h₂
  unfold O F tailCost w
  linarith only [h₁, h₂]

theorem tail_high (hk : K.Window k) (ht : k ≤ t) :
    0 ≤ K.physical k t * K.F t + K.A * t * K.quadratic k t * K.O t := by
  have hz := hk.above.le.trans ht
  have hp := hk.pos.le.trans ht
  have hh := K.middle.2.le.trans (K.xz.le.trans hz)
  have hf : 0 ≤ K.F t := mul_nonneg (sub_nonneg.mpr (K.pz.le.trans hz)) (sub_nonneg.mpr hz)
  have he : (t - 1) * (t - k) ≤ K.F t := mul_le_mul (sub_le_sub_left K.pl.le _)
    (sub_le_sub_left hk.above.le _) (sub_nonneg.mpr ht) (sub_nonneg.mpr (K.pz.le.trans hz))
  have hp' := mul_nonneg hp (sub_nonneg.mpr hh)
  have h₁ := mul_le_mul_of_nonneg_right (K.bound_high hk ht) hf
  have h₂ := mul_le_mul_of_nonneg_left (K.odd_upper hz) (mul_nonneg hp' (sub_nonneg.mpr ht))
  have h₃ := mul_le_mul_of_nonneg_left he (mul_nonneg hp' (mul_nonneg K.Ap.le K.tail_pos))
  unfold quadratic
  linarith only [h₁, h₂, h₃]

end
end SPR.N5.FixedFirst.Frame
