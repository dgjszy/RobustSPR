import SPR.N9.Descent.Peak

/-!
# Falling envelope for the later middle row
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace Range

variable (W : Range) {s b : ℝ}

theorem slope {u : ℝ} (he : W.N * (s - W.x) < W.D * W.H)
    (hu : W.x < u) (hs : u < s) :
    (s - u) * W.D ^ 2 < (s - W.x) * (1 - u) ^ 2 := by
  have hm : 0 < (1 - W.x) * (1 + W.x - 2 * s) + (s - W.x) * (u - W.x) :=
    add_pos (mul_pos W.dp (sub_pos.mpr (W.half he)))
      (mul_pos (sub_pos.mpr (hu.trans hs)) (sub_pos.mpr hu))
  unfold D
  linarith only [mul_pos hm (sub_pos.mpr hu)]

theorem late {u r : ℝ} (he : W.N * (s - W.x) < W.D * W.H)
    (hr : W.N * (s - W.x) < W.D * r) (hu : W.x < u) (hs : u < s) (hi : u < 1) :
    W.p * W.H * (s - u) * slack W.p u < r * (1 - u) ^ 2 := by
  have hl := mul_pos W.pp W.hp
  have hp := mul_pos (sub_pos.mpr (hu.trans hs)) (pow_pos (sub_pos.mpr hi) 2)
  have hc := mul_lt_mul_of_pos_left (W.slope he hu hs)
    (mul_pos hl (slack_pos W.p1 (W.xp.trans hu) hi))
  have ha := mul_le_mul_of_nonneg_left (slack_anti (p := W.p) W.xp hu) hl.le
  have hb := mul_le_mul_of_nonneg_right (ha.trans W.right) hp.le
  have hd := mul_lt_mul_of_pos_right hr (mul_pos W.dp (pow_pos (sub_pos.mpr hi) 2))
  apply lt_of_mul_lt_mul_right _ (pow_pos W.dp 2).le
  linarith only [hc,hb,hd]

end Range
end
end SPR.N9.Descent


