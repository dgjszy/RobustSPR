import SPR.N5.Proper.Bottom
import SPR.N5.Proper.Top
import SPR.N5.Proper.FirstCorner
import SPR.N5.Proper.LastCorner

/-!
# Strict separation in the open rectangle

For t > 0 the actual edges lie strictly inside all four constructed
edges. At most one numerator component can vanish there.
-/

namespace SPR.N5.Proper.Frame

noncomputable section

variable (K : Frame)

/-- A strict pairing on the interior of the physical two-axis rectangle. -/
theorem rectangle {t e j : ℝ} (ht : 0 < t)
    (he : (t - K.p) * (t - K.z) < e) (he' : e < K.A * ((t - 1) * (t - K.x)))
    (hj : (t - 1) * (t - K.q) < j) (hj' : j < K.B * ((t - K.c) * (t - K.z))) :
    0 < K.B * K.P t * e + K.A * t * (K.h - t) * j := by
  have ha := mul_pos K.aa ht
  rcases le_or_gt 0 (K.P t) with hp | hp
  · have h₁ := mul_le_mul_of_nonneg_left he.le (mul_nonneg K.bb.le hp)
    rcases le_or_gt K.h t with h | h
    · have h₂ : K.h < t := h.lt_of_ne (by
        rintro rfl
        exact (K.negative K.high.le le_rfl).not_ge hp)
      have h₃ := mul_lt_mul_of_neg_left hj'
        (mul_neg_of_pos_of_neg ha (sub_neg.mpr h₂))
      linarith only [h₁, h₃, mul_nonneg K.bb.le (K.lastCorner ht.le)]
    · have h₂ := sub_pos.mpr h
      have h₃ := mul_lt_mul_of_pos_left hj (mul_pos ha h₂)
      have h₄ : t < 1 := lt_of_not_ge fun hv ↦ (K.negative hv h.le).not_ge hp
      rcases le_total K.p t with hv | hv
      · linarith only [h₁, h₃, K.bottomCorner hv h₄.le]
      · have hq : t < K.q := by
          linarith only [h₄, K.odd, K.hc, K.z1,
            mul_le_mul_of_nonneg_right K.hb (add_pos K.xc K.zz).le]
        have hy := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hv)
          (sub_nonpos.mpr (h₄.trans K.z1).le)
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (mul_nonneg K.bb.le hp) (hy.trans he.le))
          (mul_pos (mul_pos ha h₂) ((mul_pos_of_neg_of_neg (sub_neg.mpr h₄)
            (sub_neg.mpr hq)).trans hj))
  · have h₁ := mul_lt_mul_of_neg_left he' (mul_neg_of_pos_of_neg K.bb hp)
    rcases le_total K.h t with h | h
    · have h₂ := mul_le_mul_of_nonpos_left hj'.le
        (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h))
      linarith only [h₁, h₂, mul_nonneg (mul_pos K.aa K.bb).le (K.topCorner h hp.le)]
    · have h₂ := mul_le_mul_of_nonneg_left hj.le (mul_nonneg ha.le (sub_nonneg.mpr h))
      linarith only [h₁, h₂, mul_nonneg K.aa.le (K.firstCorner ht.le)]

end
end SPR.N5.Proper.Frame
