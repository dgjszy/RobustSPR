import SPR.N9.Descent.Weight

/-!
# One upper envelope for the two middle costs
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

/-- p is the true price and x is the upper root just after the second gap. -/
structure Range where
  p : ℝ
  x : ℝ
  xp : 0 < x
  xu : x < 1
  p1 : 1 < p
  small : p * x < 1

namespace Range

variable (W : Range)

abbrev D := 1 - W.x
abbrev P := W.p * W.x
abbrev H := 1 - W.P
abbrev N := W.p * W.D + W.H

theorem pp : 0 < W.p := zero_lt_one.trans W.p1
theorem dp : 0 < W.D := sub_pos.mpr W.xu
theorem hp : 0 < W.H := sub_pos.mpr W.small
theorem np : 0 < W.N := add_pos (mul_pos W.pp W.dp) W.hp
theorem hd : W.H < W.D :=
  sub_lt_sub_left (lt_mul_of_one_lt_left W.xp W.p1) _
theorem hh : W.H < W.p * W.D := W.hd.trans (lt_mul_of_one_lt_left W.dp W.p1)

theorem large (h : 2 ≤ W.p) : W.H ≤ W.D ^ 2 := by
  unfold H P D
  linarith only [sq_nonneg W.x,mul_le_mul_of_nonneg_right h W.xp.le]

/-- The comparison to the right of the middle root. -/
theorem right : W.p * W.H * slack W.p W.x ≤ W.D * W.N := by
  rcases le_total 2 W.p with h|h
  · have he := mul_le_of_le_one_right (mul_pos W.pp W.hp).le (slack_le W.p W.x)
    have hk := mul_le_mul_of_nonneg_left (W.large h) W.pp.le
    unfold N
    linarith only [he,hk,mul_pos W.dp W.hp]
  have hm : slack W.p W.x ≤ 3 * W.D - 2 * W.H := by
    apply (min_le_right _ _).trans
    unfold D H P
    linarith
  have hk : W.H * (3 * W.D - 2 * W.H) ≤ W.D ^ 2 + W.D * W.H / 2 := by
    linarith only [sq_nonneg (4*W.D-5*W.H),sq_nonneg W.H]
  have he := mul_le_mul_of_nonneg_left hm (mul_pos W.pp W.hp).le
  have hi := mul_le_mul_of_nonneg_left hk W.pp.le
  have hu := mul_le_mul_of_nonneg_right h (mul_pos W.dp W.hp).le
  unfold N
  linarith only [he,hi,hu]

theorem narrow (h : W.p ≤ 2) : W.N < 3 * W.D := by
  have hi := mul_le_mul_of_nonneg_right h W.dp.le
  unfold N
  linarith only [W.hd,hi]

/-- Control the left point at a possibly much smaller abscissa. -/
theorem weight {b : ℝ} (hb : b < W.x) :
    8 * W.H * slack W.p b ≤ 9 * W.D * (1-b) := by
  have hl := sub_pos.mpr (hb.trans W.xu)
  have he : W.D * slack W.p b ≤ (3 * W.D - 2 * W.H) * (1-b) := by
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) W.dp.le).trans
    have h := mul_nonneg (sub_nonneg.mpr W.p1.le) (sub_nonneg.mpr hb.le)
    unfold H P D
    linarith only [h]
  have hh := mul_le_mul_of_nonneg_left he W.hp.le
  have ht := mul_nonneg (sq_nonneg (3 * W.D - 4 * W.H)) hl.le
  apply le_of_mul_le_mul_left _ W.dp
  linarith only [hh,ht]

end Range
end
end SPR.N9.Descent

