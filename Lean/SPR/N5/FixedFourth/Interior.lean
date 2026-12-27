import SPR.N5.FixedFourth.PhysicalCorner

/-!
# Open - rectangle strictness with the shear undone

The real even numerator is P(t) - Jt(h - t). For nonpositive h - t
the transformed upper bound suffices. Otherwise we use the original
odd lower bound and select the even edge by the real numerator.
-/

namespace SPR.N5.FixedFourth.Band

noncomputable section

variable (K : Band) {t : ℝ}

/-- Undo the shear in the numerator. -/
def W (t : ℝ) := K.P t - K.J * t * (K.h - t)

private theorem at_one : K.P 1 < 0 := by
  have h₁ := K.matched
  have h₂ : 0 < K.m - K.j := by
    linarith only [K.order, mul_nonneg K.gain
      (show 0 ≤ K.p + K.z - 1 - K.x by linarith only [K.room]), K.jl, K.hx, K.xz]
  unfold u L v at h₁
  unfold P v
  linarith only [h₁, mul_pos K.wt h₂]

private theorem at_x : K.P K.x < 0 := by
  have h := mul_pos (mul_pos K.hv (show 0 < 1 - K.τ by linarith only [K.half])) K.x_pos
  unfold P
  linarith only [h]

theorem between (hl : 1 ≤ t) (hr : t ≤ K.h) : K.P t < 0 := by
  have h₁ := mul_neg_of_neg_of_pos K.at_one (sub_pos.mpr (hr.trans_lt K.middle.2))
  have h₂ := mul_nonpos_of_nonpos_of_nonneg K.at_x.le (sub_nonneg.mpr hl)
  have h₃ := mul_nonneg (mul_pos (add_pos K.R_pos zero_lt_one) K.hu).le
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hr.trans K.middle.2.le)))
  apply neg_of_mul_neg_right _ K.hu.le
  unfold u at h₃ ⊢
  unfold P at h₁ h₂ ⊢
  linarith only [h₁, h₂, h₃]

private theorem lower {e o : ℝ} (ht : 0 < t) (hh : t < K.h)
    (he : K.F t < e) (he' : e < K.E t) (ho : K.O t < o) :
    0 < K.W t * e + t * (K.h - t) * o := by
  have ht' := mul_pos ht (sub_pos.mpr hh)
  have h₁ := mul_lt_mul_of_pos_left ho ht'
  rcases le_or_gt (K.W t) 0 with h | h
  · have h₂ := mul_le_mul_of_nonpos_left he'.le h
    unfold W at h₂ ⊢
    linarith only [K.firstCorner ht.le, h₁, h₂]
  have h₂ := mul_le_mul_of_nonneg_left he.le h.le
  have h₃ : t ≤ 1 := by
    by_contra! hv
    unfold W at h
    linarith only [h, K.between hv.le hh.le, mul_nonneg K.gain ht'.le]
  rcases le_total K.p t with hv | hv
  · unfold W at h₂ ⊢
    linarith only [K.bottomCorner hv h₃, h₁, h₂]
  have hf : 0 ≤ K.F t := mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hv) (sub_nonpos.mpr (hv.trans K.pz.le))
  have hg : 0 ≤ K.O t := by
    have h₄ := mul_nonneg (sub_nonneg.mpr h₃) (K.odd_pos h₃).le
    unfold O
    unfold oddLine at h₄
    linarith only [h₄]
  exact add_pos (mul_pos h (hf.trans_lt he)) (mul_pos ht' (hg.trans_lt ho))

/-- A strict pairing on the original open rectangle, for every t > 0. -/
theorem inside {e o : ℝ} (ht : 0 < t)
    (he : K.F t < e) (he' : e < K.E t)
    (ho : K.O t < o) (ho' : o < K.V t + K.J * K.F t) :
    0 < K.W t * e + t * (K.h - t) * o := by
  rcases lt_trichotomy t K.h with h | rfl | h
  · exact K.lower ht h he he' ho
  · have h₁ := mul_lt_mul_of_neg_left he' (K.between K.middle.1.le le_rfl)
    unfold W
    linarith only [K.middleCorner ht.le, h₁]
  have h₁ : o - K.J * e < K.V t := by
    linarith only [ho', mul_le_mul_of_nonneg_left he.le K.gain]
  have h₂ := mul_lt_mul_of_neg_left h₁ (mul_neg_of_pos_of_neg ht (sub_neg.mpr h))
  unfold W
  rcases le_total (K.P t) 0 with hs | hs
  · linarith only [h₂, K.middleCorner ht.le, mul_le_mul_of_nonpos_left he'.le hs]
  · linarith only [h₂, K.lastCorner ht.le, mul_le_mul_of_nonneg_left he.le hs]

end
end SPR.N5.FixedFourth.Band
