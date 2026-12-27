import SPR.N5.Proper.Data

/-!
# Shearing a quintic box with fixed fourth coefficient

Subtract J times the even edge from the normalized odd edge.
The new odd upper polynomial has roots x and z. The lower one
is (t - 1)(jt - m), and j need not be positive. We keep track of
the original lower edge as well, using the same J.
-/

namespace SPR.N5.FixedFourth

noncomputable section

/-- Six parameters of the two-contact outer rectangle after the shear. -/
structure Band where
  p : ℝ
  x : ℝ
  z : ℝ
  j : ℝ
  m : ℝ
  J : ℝ
  hp : 0 < p
  pl : p < 1
  hx : 1 < x
  xz : x < z
  prod : p * z ≤ x
  room : 1 + x < p + z
  gain : 0 ≤ J
  base : 0 < j + J
  jl : j ≤ 1
  cap : m ≤ x * z
  order : J * (p + z - 1 - x) ≤ m + j - x - z
  scale : (1 - p) * (1 - j) ≤ x - p

namespace Band

variable (K : Band)

def u := K.x - 1
def v := K.z - K.x
def w := 1 - K.p
def L := K.z - 1
def y := 1 - K.j
def Y := K.y / K.L
def Z := (K.m + K.j - K.x - K.z) / K.L

theorem hu : 0 < K.u := sub_pos.mpr K.hx
theorem hv : 0 < K.v := sub_pos.mpr K.xz
theorem hw : 0 < K.w := sub_pos.mpr K.pl
theorem w_one : K.w < 1 := sub_lt_self _ K.hp
theorem uz : K.u + K.v = K.L := by unfold u v L; ring
theorem wv : K.w < K.v := by unfold w v; linarith only [K.room]
theorem ul : K.u < K.L := by linarith only [K.uz, K.hv]
theorem hl : 0 < K.L := K.hu.trans K.ul
theorem x_pos : 0 < K.x := zero_lt_one.trans K.hx
theorem z_pos : 0 < K.z := K.x_pos.trans K.xz
theorem px : K.p < K.x := K.pl.trans K.hx
theorem pz : K.p < K.z := K.px.trans K.xz
theorem hy : 0 ≤ K.y := sub_nonneg.mpr K.jl
theorem hY : 0 ≤ K.Y := div_nonneg K.hy K.hl.le
theorem YL : K.Y * K.L = K.y := div_mul_cancel₀ _ K.hl.ne'
theorem ZL : K.Z * K.L = K.m + K.j - K.x - K.z := div_mul_cancel₀ _ K.hl.ne'

theorem price : K.J * (K.v - K.w) ≤ K.Z * K.L := by
  rw [K.ZL]
  unfold v w
  linarith only [K.order]

theorem hZ : 0 ≤ K.Z := nonneg_of_mul_nonneg_left
  ((mul_nonneg K.gain (sub_nonneg.mpr K.wv.le)).trans K.price) K.hl

theorem limit : K.Y + K.Z ≤ K.u := by
  apply le_of_mul_le_mul_right _ K.hl
  have h₁ := K.YL
  unfold y at h₁
  unfold u
  rw [add_mul, K.ZL, h₁]
  unfold L
  linarith only [K.cap]

theorem pay : K.w * (K.Y * K.L) ≤ K.u + K.w := by
  rw [K.YL]
  unfold u w y
  linarith only [K.scale]

theorem yJ : K.y ≤ 1 + K.J := by unfold y; linarith only [K.base]

/-- Positive denominator in the correction for the first contact. -/
def H := 2 * K.u + 1 + K.u * (K.Y + K.Z)

/-- Deficit in the uncorrected first contact quotient. -/
def G := (K.u - 2) * K.Y - 1 - 2 * K.Y^2 - 2 * K.Z - 3 * K.Y * K.Z - K.Z^2

def d := max 0 K.G / K.H

theorem hH : 0 < K.H :=
  add_pos_of_pos_of_nonneg (by have := K.hu; linarith)
    (mul_nonneg K.hu.le (add_nonneg K.hY K.hZ))

theorem hd : 0 ≤ K.d := div_nonneg (le_max_left ..) K.hH.le

theorem dH : K.d * K.H = max 0 K.G := div_mul_cancel₀ _ K.hH.ne'

theorem covers : K.G ≤ K.d * K.H := by rw [K.dH]; exact le_max_right ..

theorem active (hg : 0 < K.G) : 4 < K.u := by
  unfold G at hg
  by_contra! hu
  linarith only [hg, K.hZ, sq_nonneg (1 - K.Y), sq_nonneg K.Y, sq_nonneg K.Z,
    mul_nonneg K.hY K.hZ, mul_le_mul_of_nonneg_right hu K.hY]

theorem gBound : K.G ≤ K.u * K.Y := by
  unfold G
  linarith only [K.hY, K.hZ, sq_nonneg K.Y, sq_nonneg K.Z, mul_nonneg K.hY K.hZ]

end Band
end
end SPR.N5.FixedFourth
