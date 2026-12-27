import SPR.N9.Descent.Range

/-!
# One parabola controls the early middle row
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace Range

variable (W : Range) {s b : ℝ}

theorem half (he : W.N * (s - W.x) < W.D * W.H) : 2 * s < 1 + W.x := by
  apply lt_of_mul_lt_mul_left _ W.np.le
  have hl : 2 * W.H < W.N := by unfold N; linarith only [W.hh]
  have hu := mul_lt_mul_of_pos_left hl W.dp
  unfold D at hu he
  linarith only [hu,he]

theorem gap (he : W.N * (s - W.x) < W.D * W.H) :
    W.p * W.D ^ 2 < W.N * (1 - s) := by
  unfold N D at he ⊢
  linarith only [he]

theorem top (he : W.N * (s - W.x) < W.D * W.H) : W.p * s < 1 := by
  have hh := mul_lt_mul_of_pos_left (W.gap he) W.pp
  apply lt_of_mul_lt_mul_left _ W.np.le
  unfold N D H P at hh ⊢
  have hs := sq_nonneg W.H
  unfold H P at hs
  linarith only [hh,hs]

theorem peak (he : W.N * (s - W.x) < W.D * W.H) (hs : b < s) :
    4 * W.p * W.D ^ 2 * (s - b) < W.N * (1 - b) ^ 2 := by
  have hh := mul_lt_mul_of_pos_right (W.gap he) (sub_pos.mpr hs)
  have hp := mul_nonneg W.np.le (sq_nonneg (1 + b - 2 * s))
  linarith only [hh,hp]

theorem early (he : W.N * (s - W.x) < W.D * W.H)
    (hs : W.x < s) (hb : 0 < b) (hu : b < W.x) :
    W.p * W.H * (s - b) * slack W.p b < (1 - b) ^ 3 := by
  have hi := hu.trans W.xu
  have hl := sub_pos.mpr hi
  have hp := sub_pos.mpr (hu.trans hs)
  rcases le_total 2 W.p with h|h
  · have hm : W.p * (s - b) < 1 - b := by
      linarith only [W.top he,lt_mul_of_one_lt_left hb W.p1]
    have hh : W.H ≤ (1 - b) ^ 2 :=
      (W.large h).trans (pow_le_pow_left₀ W.dp.le (sub_le_sub_left hu.le _) _)
    have ha := mul_le_of_le_one_right (mul_pos (mul_pos W.pp W.hp) hp).le (slack_le W.p b)
    linarith only [ha,mul_lt_mul_of_pos_right hm W.hp,mul_le_mul_of_nonneg_right hh hl.le]
  have hc : 4 * W.p * W.D * (s - b) < 3 * (1 - b) ^ 2 := by
    apply lt_of_mul_lt_mul_left _ W.dp.le
    have hm := mul_lt_mul_of_pos_right (W.narrow h) (pow_pos hl 2)
    linarith only [W.peak he (hu.trans hs),hm]
  have ht := mul_lt_mul_of_pos_right hc (mul_pos W.hp (slack_pos W.p1 hb hi))
  have ha := mul_le_mul_of_nonneg_left (W.weight hu) (sq_nonneg (1 - b))
  apply lt_of_mul_lt_mul_left _ W.dp.le
  linarith only [ht,ha,mul_pos W.dp (pow_pos hl 3)]

end Range
end
end SPR.N9.Descent


