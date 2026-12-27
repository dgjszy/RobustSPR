import SPR.N5.Saturation.Low
import SPR.N5.Saturation.Edges

/-!
# Strict positivity on the open physical rectangle

Below h and above k the worst odd value is the lower edge. In between
we use the virtual upper edge. Both zeros of the odd numerator are
included.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

variable {k t f o : ℝ}

private theorem low_corner (hk : K.Window k) (ht : 0 ≤ t) (hl : t ≤ 1)
    (hp : 0 ≤ K.physical k t) :
    0 ≤ K.physical k t * K.F t + K.A * t * K.quadratic k t * K.O t := by
  rcases le_total K.p t with h | h
  · have h₁ : t - K.p ≤ K.w * t := by
      unfold w
      linarith only [mul_le_mul_of_nonneg_left hl K.hp.le]
    have h₂ : (t - K.p) * (K.z - t) ≤ K.w * t * K.D :=
      mul_le_mul h₁ (sub_le_sub_left h _) (sub_nonneg.mpr (hl.trans (K.hx.trans K.xz).le))
        (mul_nonneg K.hw.le ht)
    unfold F
    linarith only [mul_le_mul_of_nonneg_left h₂ hp, mul_le_mul_of_nonneg_left
      (K.low_bound hk h hl) ht]
  have hf : 0 ≤ K.F t := mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans K.pz.le))
  have ho : 0 ≤ K.O t := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (h.trans (K.pz.le.trans K.q_large)) K.bp.le))
  have hq : 0 ≤ K.quadratic k t := mul_nonneg (sub_nonneg.mpr
    (h.trans (K.pz.le.trans hk.above.le))) (sub_nonneg.mpr (hl.trans K.middle.1.le))
  exact add_nonneg (mul_nonneg hp hf)
    (mul_nonneg (mul_nonneg (mul_nonneg K.Ap.le ht) hq) ho)

private theorem small_test (hk : K.Window k) (ht : 0 < t) (hh : t < K.h)
    (he : K.F t < f) (he' : f < K.A * K.E t) (ho : K.O t < o) :
    0 < K.physical k t * f + K.A * t * K.quadratic k t * o := by
  have hu := hh.trans (K.middle.2.trans (K.xz.trans hk.above))
  have hq : 0 < K.quadratic k t := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hh)
  have h₁ := mul_lt_mul_of_pos_left ho (mul_pos (mul_pos K.Ap ht) hq)
  rcases le_or_gt (K.physical k t) 0 with hp | hp
  · linarith only [h₁, mul_nonneg K.Ap.le (K.first_low hk ht.le hu.le),
      mul_le_mul_of_nonpos_left he'.le hp]
  have hl : t ≤ 1 := by
    by_contra! h
    have hh₁ := K.negative hk h.le (hh.trans K.middle.2).le
    unfold physical at hp
    linarith only [hp, hh₁, mul_nonneg (mul_nonneg (mul_nonneg K.Ap.le K.gain) ht.le) hq.le]
  linarith only [h₁, K.low_corner hk ht.le hl hp.le, mul_le_mul_of_nonneg_left he.le hp.le]

private theorem large_test (hk : K.Window k) (hh : k < t)
    (he : K.F t < f) (he' : f < K.A * K.E t) (ho : K.O t < o) :
    0 < K.physical k t * f + K.A * t * K.quadratic k t * o := by
  have hu := K.middle.2.trans (K.xz.trans (hk.above.trans hh))
  have ht := hk.pos.trans hh
  have hq : 0 < K.quadratic k t :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr hu)
  have h₁ := mul_lt_mul_of_pos_left ho (mul_pos (mul_pos K.Ap ht) hq)
  rcases le_total (K.physical k t) 0 with hp | hp
  · linarith only [h₁, mul_nonneg K.Ap.le (K.first_high hk hh.le),
      mul_le_mul_of_nonpos_left he'.le hp]
  linarith only [h₁, K.tail_high hk hh.le, mul_le_mul_of_nonneg_left he.le hp]

private theorem mid_test (hk : K.Window k) (ht : K.h < t) (hh : t < k)
    (he : K.F t < f) (he' : f < K.A * K.E t) (ho' : o < K.V t + K.J * K.F t) :
    0 < K.physical k t * f + K.A * t * K.quadratic k t * o := by
  have h₀ := K.middle.1.trans ht
  have hp := zero_lt_one.trans h₀
  have hq : K.quadratic k t < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hh) (sub_neg.mpr ht)
  have h₁ : o - K.J * f < K.V t := by
    linarith only [ho', mul_le_mul_of_nonneg_left he.le K.gain]
  have h₂ := mul_lt_mul_of_neg_left h₁ (mul_neg_of_pos_of_neg (mul_pos K.Ap hp) hq)
  unfold physical
  rcases le_or_gt (K.cubic k t) 0 with h | h
  · linarith only [h₂, mul_nonneg K.Ap.le (K.middle_all hk hp.le hh.le),
      mul_le_mul_of_nonpos_left he'.le h]
  have hx : K.x ≤ t := le_of_not_gt fun hx ↦ (K.negative hk h₀.le hx.le).not_ge h.le
  linarith only [h₂, K.last_mid hx hh.le, mul_le_mul_of_nonneg_left he.le h.le]

/-- The same coefficients work for every interior point on both axes. -/
theorem strict_inside (hk : K.Window k) (ht : 0 < t)
    (he : K.F t < f) (he' : f < K.A * K.E t)
    (ho : K.O t < o) (ho' : o < K.V t + K.J * K.F t) :
    0 < K.physical k t * f + K.A * t * K.quadratic k t * o := by
  rcases lt_trichotomy t K.h with h | rfl | h
  · exact K.small_test hk ht h he he' ho
  · have hp := K.negative hk K.middle.1.le K.middle.2.le
    have he₁ : K.E K.h < 0 := mul_neg_of_pos_of_neg
      (sub_pos.mpr K.middle.1) (sub_neg.mpr K.middle.2)
    have hf := he'.trans (mul_neg_of_pos_of_neg K.Ap he₁)
    simpa only [physical, quadratic, sub_self, mul_zero, sub_zero, zero_mul, add_zero]
      using mul_pos_of_neg_of_neg hp hf
  rcases lt_trichotomy t k with h' | heq | h'
  · exact K.mid_test hk h h' he he' ho'
  · subst t
    have hx := K.xz.trans hk.above
    have hp : 0 < K.cubic k k := by
      have h₁ : 0 < K.E k := mul_pos (sub_pos.mpr (K.hx.trans hx)) (sub_pos.mpr hx)
      simpa only [cubic, sub_self, zero_mul, zero_add] using
        mul_pos (mul_pos K.sum_pos h₁) (sub_pos.mpr hk.above)
    have hf : 0 < K.F k := mul_pos (sub_pos.mpr (K.pz.trans hk.above))
      (sub_pos.mpr hk.above)
    simpa only [physical, quadratic, sub_self, mul_zero, sub_zero, zero_mul, add_zero]
      using mul_pos hp (hf.trans he)
  exact K.large_test hk h' he he' ho

end
end SPR.N5.FixedFirst.Frame
