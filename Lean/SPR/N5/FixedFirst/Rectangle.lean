import SPR.N5.FixedFirst.Bottom

/-!
# Strict positivity on the open physical rectangle

The real numerator is obtained by undoing the shear. A test below the
small root and the value at h are included separately.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def W (t : ℝ) := K.P t - K.A * K.J * t * (K.h - t)

private theorem at_one : K.P 1 < 0 := by
  have h₁ := K.matched
  have h₂ : 0 < K.m - K.j := by
    linarith only [K.ZL, mul_nonneg K.hZ K.hL.le, K.hy, K.hx, K.xz,
      show K.y = 1 - K.j by rfl]
  unfold u L v at h₁
  unfold P v
  linarith only [h₁, mul_pos K.wt h₂]

private theorem at_x : K.P K.x < 0 := by
  have h := mul_pos (mul_pos K.hv (show 0 < 1 - K.τ by linarith only [K.half])) K.xp
  unfold P
  linarith only [h]

theorem between {t : ℝ} (hl : 1 ≤ t) (hr : t ≤ K.h) : K.P t < 0 := by
  have h₁ := mul_neg_of_neg_of_pos K.at_one (sub_pos.mpr (hr.trans_lt K.middle.2))
  have h₂ := mul_nonpos_of_nonpos_of_nonneg K.at_x.le (sub_nonneg.mpr hl)
  have h₃ := mul_nonneg (mul_pos (add_pos K.R_pos zero_lt_one) K.hu).le
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hr.trans K.middle.2.le)))
  apply neg_of_mul_neg_right _ K.hu.le
  unfold u at h₃ ⊢
  unfold P at h₁ h₂ ⊢
  linarith only [h₁, h₂, h₃]

private theorem under (fix : K.q = K.B * K.c * K.z) {t : ℝ} (hl : t ≤ K.p) : 0 ≤ K.O t := by
  have h₀ := hl.trans K.pl.le
  have h₁ : K.b * t ≤ (1 + K.J) * K.c * K.z := by
    have hj := add_pos_of_pos_of_nonneg zero_lt_one K.gain
    calc
      _ ≤ K.b := mul_le_of_le_one_right K.bp.le h₀
      _ ≤ 1 + K.J := K.b_le
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left K.hc.le hj.le,
          mul_le_mul_of_nonneg_left (K.hx.trans K.xz).le
            (mul_pos hj (zero_lt_one.trans K.hc)).le]
  unfold O
  rw [fix, ← mul_assoc K.b, ← mul_assoc K.b, K.b_eq]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₀) (sub_nonpos.mpr h₁)

private theorem lower (fix : K.q = K.B * K.c * K.z) {t f o : ℝ} (ht : 0 < t) (hh : t < K.h)
    (he : K.F t < f) (he' : f < K.A * K.E t) (ho : K.O t < o) :
    0 < K.W t * f + K.A * t * (K.h - t) * o := by
  have ht' := mul_pos (mul_pos K.Ap ht) (sub_pos.mpr hh)
  have h₁ := mul_lt_mul_of_pos_left ho ht'
  rcases le_or_gt (K.W t) 0 with h | h
  · have h₂ := mul_le_mul_of_nonpos_left he'.le h
    unfold W at h₂ ⊢
    linarith only [mul_nonneg K.Ap.le (K.firstCorner ht.le), h₁, h₂]
  have hp : 0 < K.P t := by
    unfold W at h
    linarith only [h, mul_nonneg K.gain ht'.le]
  have h₂ := mul_le_mul_of_nonneg_left he.le h.le
  have h₃ : t ≤ 1 := le_of_not_gt fun h' ↦ hp.not_ge (K.between h'.le hh.le).le
  rcases le_total K.p t with hv | hv
  · unfold W at h₂ ⊢
    linarith only [K.bottomCorner fix hv h₃ hp.le, h₁, h₂]
  have hf : 0 ≤ K.F t := mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hv) (sub_nonpos.mpr (hv.trans K.pz.le))
  exact add_pos (mul_pos h (hf.trans_lt he)) (mul_pos ht' ((K.under fix hv).trans_lt ho))

/-- The rectangle is stated in the original even and rescaled odd axes. -/
theorem inside (fix : K.q = K.B * K.c * K.z) {t f o : ℝ} (ht : 0 < t)
    (he : K.F t < f) (he' : f < K.A * K.E t)
    (ho : K.O t < o) (ho' : o < K.V t + K.J * K.F t) :
    0 < K.W t * f + K.A * t * (K.h - t) * o := by
  rcases lt_trichotomy t K.h with h | rfl | h
  · exact K.lower fix ht h he he' ho
  · have h₁ := mul_lt_mul_of_neg_left he' (K.between K.middle.1.le le_rfl)
    unfold W
    linarith only [mul_nonneg K.Ap.le (K.middleCorner ht.le), h₁]
  have h₁ : o - K.J * f < K.V t := by
    linarith only [ho', mul_le_mul_of_nonneg_left he.le K.gain]
  have h₂ := mul_lt_mul_of_neg_left h₁ (mul_neg_of_pos_of_neg (mul_pos K.Ap ht) (sub_neg.mpr h))
  unfold W
  rcases le_total (K.P t) 0 with hs | hs
  · linarith only [h₂, mul_nonneg K.Ap.le (K.middleCorner ht.le),
      mul_le_mul_of_nonpos_left he'.le hs]
  · linarith only [h₂, K.lastCorner ht.le, mul_le_mul_of_nonneg_left he.le hs]

end
end SPR.N5.FixedFirst.Frame
