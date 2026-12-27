import SPR.General.Split.Bands

/-!
# Quintic two - contact coordinates

Squared frequencies have been rescaled so that the first contact is 1.
The constant coefficient is fixed. A single interpolation parameter works
even when the middle gap closes, i.e. when c = x.
-/

namespace SPR.N5.Proper

noncomputable section

/-- Four quadratic axis edges after closing the two outside root gaps. -/
structure Frame where
  p : ℝ
  c : ℝ
  x : ℝ
  z : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  hp : 0 < p
  pl : p < 1
  hc : 1 < c
  cx : c ≤ x
  xz : x < z
  ha : 1 ≤ A
  hb : 1 ≤ B
  fixed : p * z = A * x
  even : A * (1 + x) ≤ p + z
  odd : B * (c + z) ≤ 1 + q
  last : q ≤ B * c * z

namespace Frame

variable (K : Frame)

theorem x1 : 1 < K.x := K.hc.trans_le K.cx
theorem z1 : 1 < K.z := K.x1.trans K.xz
theorem xp : K.p < K.x := K.pl.trans K.x1
theorem zp : K.p < K.z := K.pl.trans K.z1
theorem cz : K.c < K.z := K.cx.trans_lt K.xz
theorem xc : 0 < K.c := zero_lt_one.trans K.hc
theorem xx : 0 < K.x := zero_lt_one.trans K.x1
theorem zz : 0 < K.z := zero_lt_one.trans K.z1
theorem aa : 0 < K.A := zero_lt_one.trans_le K.ha
theorem bb : 0 < K.B := zero_lt_one.trans_le K.hb

/-- Interpolation weight on the first interval. -/
def θ : ℝ := (K.z - 1) / ((K.q - 1) / K.B + (K.z - K.c))

/-- The odd numerator axis has its only root here. -/
def h : ℝ := 1 + K.θ * (K.x - 1)

/-- The second root of the auxiliary quadratic t(t-D). -/
def D : ℝ := K.z - K.θ * (K.z - K.c)

/-- Adjustment of the even interpolant at the last contact. -/
def R : ℝ :=
  (K.z - K.c) * K.z * (K.A * (K.z - K.h) - K.θ * (K.z - K.p)) /
    ((K.z - K.x) * (K.z - 1) * (K.z - K.p))

/-- Even numerator axis, prior to multiplication by B/A. -/
def P (t : ℝ) : ℝ := K.R * (t - 1) * (t - K.x) + t * (t - K.D)

private theorem denominator :
    2 * (K.z - 1) ≤ (K.q - 1) / K.B + (K.z - K.c) := by
  rw [← sub_le_iff_le_add, le_div_iff₀ K.bb]
  linarith only [K.odd, K.hb]

private theorem den_pos : 0 < (K.q - 1) / K.B + (K.z - K.c) :=
  lt_of_lt_of_le (by have := K.z1; linarith) K.denominator

theorem weight : 0 < K.θ := div_pos (sub_pos.mpr K.z1) K.den_pos

theorem half : 2 * K.θ ≤ 1 := by
  rw [θ, ← mul_div_assoc, div_le_iff₀ K.den_pos]
  simpa only [one_mul] using K.denominator

theorem first : K.B * (K.D - 1) = K.θ * (K.q - 1) := by
  have h₁ := div_mul_cancel₀ (K.z - 1) K.den_pos.ne'
  change K.θ * _ = _ at h₁
  unfold D
  linear_combination -K.B * h₁ + K.θ * (div_mul_cancel₀ (K.q - 1) K.bb.ne')

theorem high : 1 < K.h := lt_add_of_pos_right _ (mul_pos K.weight (sub_pos.mpr K.x1))

theorem low : K.h < K.x := by
  unfold h
  nlinarith only [K.x1, mul_le_mul_of_nonneg_right K.half (sub_nonneg.mpr K.x1.le)]

theorem gap : K.h < K.D := by
  unfold h D
  have h₁ := mul_le_mul_of_nonneg_right K.half (sub_nonneg.mpr K.x1.le)
  have h₂ := mul_le_mul_of_nonneg_right K.half (sub_nonneg.mpr K.cz.le)
  linarith only [h₁, h₂, K.hc, K.xz]

theorem large : (K.z - 1) / 2 ≤ K.D - 1 := by
  unfold D
  linarith only [K.hc, mul_le_mul_of_nonneg_right K.half (sub_nonneg.mpr K.cz.le)]

theorem small : K.D < K.z := sub_lt_self _ (mul_pos K.weight (sub_pos.mpr K.cz))

theorem r_eq :
    K.R * ((K.z - K.x) * (K.z - 1) * (K.z - K.p)) =
      (K.z - K.c) * K.z * (K.A * (K.z - K.h) - K.θ * (K.z - K.p)) :=
  div_mul_cancel₀ _ (mul_pos (mul_pos (sub_pos.mpr K.xz)
    (sub_pos.mpr K.z1)) (sub_pos.mpr K.zp)).ne'

/-- The fixed constant supplies an upper bound on the bottom root gap. -/
theorem bottom : (1 - K.p) * K.z ≤ K.z - K.x := by
  linarith only [K.fixed, mul_le_mul_of_nonneg_right K.ha K.xx.le]

end Frame
end
end SPR.N5.Proper
