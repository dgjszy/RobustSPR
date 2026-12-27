import SPR.N9.Cross.Affine

/-!
# Coordinates for a directed price on the self-reciprocal chart
-/

namespace SPR.N9.Cross

noncomputable section

theorem f_lt {n z : ℝ} (hn : 0 < n) (hz : 0 < z) : f n z < n := by
  rw [f,div_lt_iff₀ (by positivity)]
  nlinarith

theorem f_below {n z : ℝ} (hn : 0 < n) (hz : 1 < z) : f n z < z - 1 := by
  have hp := zero_lt_one.trans hz
  rw [f,div_lt_iff₀ (by positivity)]
  nlinarith

/-- The paired negative-root distances t and s share the central gap n.
B is the distant copy of b and q encodes the common intermediate point. -/
structure Domain where
  n : ℝ
  s : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  B : ℝ
  q : ℝ
  np : 0 < n
  sp : 0 < s
  tp : 0 < t
  ap : 1 < a
  ab : a < b
  Bp : 1 < B
  qp : 0 < q
  prod : (n + t) * (n + s) = n * (n + 1)
  cheap : s < f n a
  far : t < f n B

namespace Domain

variable (C : Domain)

def p := f C.n C.a
def m := f C.n C.b
def x := C.n / C.t - 1
def y := C.n / C.s - 1
def d := 3 + C.x + C.y
def L := (2 + C.x) * (2 + C.y)
def u := (C.p - C.s) / (C.n - C.p)
def U := 1 + C.u
def v := (C.b - C.a) * (C.n - C.s) / (C.n * (C.n + 1))
def V := C.U + C.v
def w := (C.B - (1 + C.t)) / C.b
def D := (2 + C.x) * C.y * C.u + ((C.d + (1 + C.y)) * C.U + C.x * C.y * C.u) * C.q
def Z := (C.n + C.t) * (1 + C.t) * C.d * C.U / C.D

theorem a₀ : 0 < C.a := zero_lt_one.trans C.ap
theorem b₀ : 0 < C.b := C.a₀.trans C.ab
theorem psmall : C.p < C.n := f_lt C.np C.a₀
theorem sn : C.s < C.n := C.cheap.trans C.psmall
theorem tn : C.t < C.n := C.far.trans (f_lt C.np (zero_lt_one.trans C.Bp))
theorem xp : 0 < C.x := sub_pos.mpr ((one_lt_div C.tp).mpr C.tn)
theorem yp : 0 < C.y := sub_pos.mpr ((one_lt_div C.sp).mpr C.sn)
theorem dp : 0 < C.d := add_pos (add_pos (by norm_num) C.xp) C.yp
theorem up : 0 < C.u := div_pos (sub_pos.mpr C.cheap) (sub_pos.mpr C.psmall)
theorem Up : 0 < C.U := add_pos one_pos C.up
theorem vp : 0 < C.v := div_pos (mul_pos (sub_pos.mpr C.ab) (sub_pos.mpr C.sn))
  (mul_pos C.np (add_pos C.np one_pos))
theorem Vp : 0 < C.V := add_pos C.Up C.vp

theorem wp : 0 < C.w := by
  have h := C.far.trans (f_below C.np C.Bp)
  exact div_pos (by linarith only [h]) C.b₀

theorem Dp : 0 < C.D := by
  have := C.xp
  have := C.yp
  have := C.dp
  have := C.Up
  have := C.up
  have := C.qp
  unfold D
  positivity

end Domain
end
end SPR.N9.Cross

