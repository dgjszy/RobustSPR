import SPR.N5.Proper.Weights

/-!
# Upper edges and the middle gap

In the gap both upper edges are nonpositive. On either side one
interpolation identity controls the upper - upper pairing.
-/

namespace SPR.N5.Proper.Frame

noncomputable section

variable (K : Frame) {t : ℝ}

theorem positive (ht : K.z ≤ t) : 0 < K.P t :=
  add_pos (mul_pos (mul_pos K.rpos (sub_pos.mpr (K.z1.trans_le ht)))
    (sub_pos.mpr (K.xz.trans_le ht)))
    (mul_pos (K.zz.trans_le ht) (sub_pos.mpr (K.small.trans_le ht)))

theorem negative (h₁ : 1 ≤ t) (h₂ : t ≤ K.h) : K.P t < 0 :=
  add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg K.rpos.le (sub_nonneg.mpr h₁))
      (sub_nonpos.mpr (h₂.trans K.low.le)))
    (mul_neg_of_pos_of_neg (zero_lt_one.trans_le h₁) (sub_neg.mpr (h₂.trans_lt K.gap)))

private theorem middle (t : ℝ) :
    K.P t * ((t - 1) * (t - K.x)) + t * (K.h - t) * ((t - K.c) * (t - K.z)) =
      K.R * ((t - 1) * (t - K.x))^2 + t * (
        K.θ * (t - K.x) * ((K.z - 1) * (t - K.x) + (K.x - K.c) * (t - 1)) +
        (K.x - K.c) * (K.h - t) * (t - K.z)) := by
  unfold P D h
  ring

/-- The upper corner is needed when both numerator axes are nonpositive. -/
theorem topCorner (ht : K.h ≤ t) (hs : K.P t ≤ 0) :
    0 ≤ K.P t * ((t - 1) * (t - K.x)) + t * (K.h - t) * ((t - K.c) * (t - K.z)) := by
  have h₁ := (K.high.trans_le ht).le
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ : t ≤ K.z := le_of_not_gt fun h ↦ (K.positive h.le).not_ge hs
  have h₄ := sub_nonneg.mpr K.cx
  by_cases hc : K.c ≤ t ∧ t ≤ K.x
  · exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hs
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) (sub_nonpos.mpr hc.2)))
      (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos h₂.le (sub_nonpos.mpr ht))
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.1) (sub_nonpos.mpr h₃)))
  rw [K.middle]
  refine add_nonneg (mul_nonneg K.rpos.le (sq_nonneg _)) (mul_nonneg h₂.le
    (add_nonneg ?_ (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos h₄ (sub_nonpos.mpr ht)) (sub_nonpos.mpr h₃))))
  rcases le_total K.x t with hx | hx
  · exact mul_nonneg (mul_nonneg K.weight.le (sub_nonneg.mpr hx))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr K.z1.le) (sub_nonneg.mpr hx))
        (mul_nonneg h₄ (sub_nonneg.mpr h₁)))
  · have hc' : t < K.c := lt_of_not_ge fun h ↦ hc ⟨h, hx⟩
    apply mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos K.weight.le (sub_nonpos.mpr hx))
    linarith only [mul_nonneg (sub_nonneg.mpr K.z1.le) (sub_nonneg.mpr hc'.le),
      mul_nonneg h₄ (sub_nonneg.mpr h₃)]

end
end SPR.N5.Proper.Frame
