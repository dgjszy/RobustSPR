import SPR.N5.FixedFirst.Shear

/-!
# Interpolation correction and its active range

A positive first contact deficit forces a wide gap. With fixed odd
constant it also forces a large shear. Both implications are quantitative.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def H := 2 * K.u + 1 + K.u * (K.Y + K.Z)
def G := (K.u - 2) * K.Y - 1 - 2 * K.Y^2 - 2 * K.Z - 3 * K.Y * K.Z - K.Z^2
def d := max 0 K.G / K.H

theorem hH : 0 < K.H := by
  have := K.hu
  have := K.hY
  have := K.hZ
  unfold H
  positivity

theorem hd : 0 ≤ K.d := div_nonneg (le_max_left ..) K.hH.le
theorem dH : K.d * K.H = max 0 K.G := div_mul_cancel₀ _ K.hH.ne'
theorem covers : K.G ≤ K.d * K.H := by rw [K.dH]; exact le_max_right ..
theorem d_zero (hg : K.G ≤ 0) : K.d = 0 := by rw [d, max_eq_left hg, zero_div]

theorem G_le : K.G ≤ (K.u - 4) * K.Y := by
  unfold G
  linarith only [sq_nonneg (1 - K.Y), sq_nonneg K.Y, K.hZ, mul_nonneg K.hY K.hZ, sq_nonneg K.Z]

theorem d_small : K.d ≤ K.Y := by
  rw [d, div_le_iff₀ K.hH]
  refine max_le (mul_nonneg K.hY K.hH.le) (K.G_le.trans ?_)
  have h : K.u - 4 ≤ K.H := by
    unfold H
    linarith only [K.hu, mul_nonneg K.hu.le (add_nonneg K.hY K.hZ)]
  exact (mul_le_mul_of_nonneg_right h K.hY).trans_eq (mul_comm ..)

theorem d_le : K.d ≤ 1 := by
  rw [d, div_le_iff₀ K.hH, one_mul]
  refine max_le K.hH.le (K.G_le.trans ?_)
  unfold H
  linarith only [K.hu, K.hY, mul_nonneg K.hu.le K.hZ]

theorem active (hg : 0 < K.G) : 4 < K.u :=
  sub_pos.mp (pos_of_mul_pos_left (hg.trans_le K.G_le) K.hY)

theorem gap (hg : 0 < K.G) : 2 * (K.Y + K.Z) < K.u := by
  have h : 0 < (K.u - 2 * (K.Y + K.Z)) * K.Y := by
    unfold G at hg
    linarith only [hg, K.hY, K.hZ, mul_nonneg K.hY K.hZ, sq_nonneg K.Z]
  exact sub_pos.mp (pos_of_mul_pos_left h K.hY)

theorem large (hf : K.q = K.B * K.c * K.z) (hg : 0 < K.G) : 2 < K.J := by
  have h : K.r ≤ K.L := by
    linarith only [K.total, K.he, K.hg, mul_le_mul_of_nonneg_right K.hw1 K.hL.le]
  apply lt_of_mul_lt_mul_right _ K.hL.le
  linarith only [K.cost hf, mul_le_mul_of_nonneg_left h K.gain,
    mul_lt_mul_of_pos_right (K.gap hg) K.hL, mul_lt_mul_of_pos_right (K.active hg) K.hL]

theorem height (hf : K.q = K.B * K.c * K.z) (hg : 0 < K.G) : 2 * K.Y * K.L ≤ 3 * K.A * K.J := by
  linarith only [K.YL, K.y_le, K.large hf hg, mul_le_mul_of_nonneg_right K.ha K.gain]

theorem d_total : K.u * K.d ≤ K.u - K.Y - K.Z := by
  rcases le_or_gt K.G 0 with hg | hg
  · rw [K.d_zero hg, mul_zero]
    linarith only [K.limit]
  have ha := K.active hg
  apply le_of_mul_le_mul_right _ K.hH
  rw [mul_assoc, K.dH, max_eq_right hg.le]
  unfold G H
  linarith only [K.Y_le, K.hu, sq_nonneg K.u, mul_nonneg
    (show 0 ≤ K.u^2 - 1 by nlinarith only [ha]) K.hZ,
    mul_nonneg K.hu.le (sq_nonneg K.Y), mul_nonneg K.hu.le (mul_nonneg K.hY K.hZ)]

end
end SPR.N5.FixedFirst.Frame
