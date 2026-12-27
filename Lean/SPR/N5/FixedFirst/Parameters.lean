import SPR.N5.Proper.Normalize

/-!
# Shared quintic parameters for proper and saturated synthesis

Normalize the adjusted squared frequencies by the first contact. The odd constant is
fixed exactly when q = B * c * z.
We keep the positive gap g produced at the even edges by the strict cuts.
-/

namespace SPR.N5.FixedFirst

noncomputable section

/-- The normalized outer rectangle before shearing the odd coordinate. -/
structure Frame where
  p : ℝ
  c : ℝ
  x : ℝ
  z : ℝ
  A : ℝ
  B : ℝ
  q : ℝ
  hp : 0 < p
  pl : p < 1
  hc : 1 < c
  cx : c ≤ x
  ha : 1 ≤ A
  hb : 1 ≤ B
  prod : p * z ≤ A * x
  room : A * (1 + x) < p + z
  odd : B * (c + z) ≤ 1 + q
  upper : q ≤ B * c * z

namespace Frame

variable (K : Frame)

def u := K.x - 1
def v := K.z - K.x
def w := 1 - K.p
def C := K.x - K.p
def L := K.z - 1
def D := K.z - K.p
def e := K.A - 1
def g := K.p + K.z - K.A * (1 + K.x)
def r := K.A * K.x - K.p * K.z

theorem Ap : 0 < K.A := zero_lt_one.trans_le K.ha
theorem Bp : 0 < K.B := zero_lt_one.trans_le K.hb
theorem hx : 1 < K.x := K.hc.trans_le K.cx
theorem xp : 0 < K.x := zero_lt_one.trans K.hx
theorem pc : K.p < K.c := K.pl.trans K.hc
theorem px : K.p < K.x := K.pc.trans_le K.cx
theorem hu : 0 < K.u := sub_pos.mpr K.hx
theorem hw : 0 < K.w := sub_pos.mpr K.pl
theorem hw1 : K.w ≤ 1 := sub_le_self _ K.hp.le
theorem hC : 0 < K.C := sub_pos.mpr K.px
theorem he : 0 ≤ K.e := sub_nonneg.mpr K.ha
theorem hg : 0 < K.g := sub_pos.mpr K.room
theorem hr : 0 ≤ K.r := sub_nonneg.mpr K.prod

theorem C_eq : K.C = K.u + K.w := by unfold C u w; ring
theorem L_eq : K.L = K.C + K.e * (K.x + 1) + K.g := by unfold L C e g; ring
theorem D_eq : K.D = K.L + K.w := by unfold D L w; ring
theorem L_big : K.A * K.u + K.w < K.L := by
  unfold u w L
  linarith only [K.room, K.ha]

theorem C_lt : K.C < K.L := by
  rw [K.L_eq]
  linarith only [K.hg, mul_nonneg K.he (add_pos K.xp zero_lt_one).le]

theorem xz : K.x < K.z := by
  have h := K.C_lt
  unfold C L at h
  linarith only [h, K.pl]

theorem pz : K.p < K.z := K.px.trans K.xz
theorem zp : 0 < K.z := K.xp.trans K.xz
theorem hL : 0 < K.L := K.hC.trans K.C_lt
theorem hD : 0 < K.D := sub_pos.mpr K.pz
theorem hv : 0 < K.v := sub_pos.mpr K.xz
theorem uv : K.u + K.v = K.L := by unfold u v L; ring
theorem ul : K.u < K.L := by linarith only [K.uv, K.hv]

theorem D_lower : K.A * (K.C + K.w) ≤ K.D := by
  unfold C w D
  linarith only [K.room, mul_le_mul_of_nonneg_right K.ha K.hp.le]

theorem D_upper : K.D ≤ K.A * (K.u + 2) + K.g := by
  unfold D u g
  linarith only [K.hp]

theorem total : K.r + K.g = K.w * K.L - K.e := by unfold r g w L e; ring

theorem residual : K.A * K.C * K.w = K.r + K.e * K.p^2 + K.p * K.g := by
  unfold C w r e g
  ring

end Frame
end
end SPR.N5.FixedFirst
