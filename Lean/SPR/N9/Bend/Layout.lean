import SPR.N9.Bend.Shape

/-!
# Ordered distances from the second first-region contact
-/

namespace SPR.N9.Bend

noncomputable section


/-- The real root order, the scale and the affine remainder of a four-contact sheet. -/
structure Layout where
  a : ℝ
  b : ℝ
  r : ℝ
  c : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  d : ℝ
  h : ℝ
  j : ℝ
  l : ℝ
  m : ℝ
  q : ℝ
  z : ℝ
  k : ℝ
  w : ℝ
  rp : 0 < r
  ra : r < a
  ab : a < b
  bc : b < c
  cs : c < s
  su : s < u
  uv : u < v
  vd : v < d
  dh : d < h
  hj : h < j
  jl : j < l
  lm : l < m
  mq : m < q
  qz : q < z
  step : u = a + 1
  start : 2 < a
  kn : 0 ≤ k
  wn : 0 ≤ w
  base : 0 < k * b + w

namespace Layout
variable (T : Layout)

def g := T.u - T.b
def R (t : ℝ) := T.g / (t - T.b)
def coord (t : ℝ) := T.b - T.g * t

theorem bp : 0 < T.b := T.rp.trans (T.ra.trans T.ab)
theorem rb : T.r < T.b := T.ra.trans T.ab
theorem bs : T.b < T.s := T.bc.trans T.cs
theorem bu : T.b < T.u := T.bs.trans T.su
theorem gp : 0 < T.g := sub_pos.mpr T.bu
theorem g1 : T.g < 1 := by unfold g; linarith only [T.ab,T.step]
theorem bv : T.b < T.v := T.bu.trans T.uv
theorem bd : T.b < T.d := T.bv.trans T.vd
theorem bh : T.b < T.h := T.bd.trans T.dh
theorem bj : T.b < T.j := T.bh.trans T.hj
theorem bl : T.b < T.l := T.bj.trans T.jl
theorem bm : T.b < T.m := T.bl.trans T.lm
theorem bq : T.b < T.q := T.bm.trans T.mq
theorem bz : T.b < T.z := T.bq.trans T.qz

theorem rate_pos {x : ℝ} (hx : T.b < x) : 0 < T.R x :=
  div_pos T.gp (sub_pos.mpr hx)

theorem rates {x y : ℝ} (hx : T.b < x) (hy : x < y) : T.R y < T.R x :=
  div_lt_div_of_pos_left T.gp (sub_pos.mpr hx) (sub_lt_sub_right hy _)

theorem unit : T.R T.u = 1 := div_self T.gp.ne'

/-- A unit distance from b to u. Positive arguments point towards a. -/
def shape : Shape where
  n := T.g / T.b
  p := T.g / (T.b - T.r)
  s := T.R T.s
  c := T.R T.c
  V := T.R T.v
  D := T.R T.d
  H := T.R T.h
  J := T.R T.j
  L := T.R T.l
  M := T.R T.m
  Q := T.R T.q
  Z := T.R T.z
  τ := T.g * T.k / (T.k * T.b + T.w)
  y := (T.b - T.a) / T.g
  np := div_pos T.gp T.bp
  nh := by
    rw [div_le_div_iff₀ T.bp (by norm_num : (0 : ℝ) < 2)]
    linarith only [T.g1,T.start,T.ab]
  pn := div_lt_div_of_pos_left T.gp (sub_pos.mpr T.rb) (sub_lt_self _ T.rp)
  s1 := T.unit.symm.trans_lt (T.rates T.bs T.su)
  cs := T.rates T.bc T.cs
  V1 := (T.rates T.bu T.uv).trans_eq T.unit
  DV := T.rates T.bv T.vd
  HD := T.rates T.bd T.dh
  JH := T.rates T.bh T.hj
  LJ := T.rates T.bj T.jl
  ML := T.rates T.bl T.lm
  QM := T.rates T.bm T.mq
  ZQ := T.rates T.bq T.qz
  Zp := T.rate_pos T.bz
  τn := div_nonneg (mul_nonneg T.gp.le T.kn) T.base.le
  τh := by
    rw [div_le_div_iff₀ T.base T.bp]
    linarith only [mul_nonneg T.gp.le T.wn]
  yp := div_pos (sub_pos.mpr T.ab) T.gp
  py := by
    rw [div_mul_div_comm,div_lt_one (mul_pos (sub_pos.mpr T.rb) T.gp)]
    linarith only [mul_pos (sub_pos.mpr T.ra) T.gp]
  ny := by
    rw [div_mul_div_comm,← mul_div_assoc,div_le_iff₀ (mul_pos T.bp T.gp)]
    have h : 3 * (T.b - T.a) < T.b := by linarith only [T.bu,T.start,T.step]
    linarith only [mul_lt_mul_of_pos_left h T.gp]

end Layout

end
end SPR.N9.Bend

