import Mathlib.Tactic

/-!
# Scale44 coordinates without the short-chord field
-/
namespace SPR.N9.Wide
noncomputable section

/-- The early distances are divided by s-r. The late ones are reciprocals
in this same unit. The lower odd roots have coordinates i, K and N. -/
structure Geometry where
  s : ℝ
  z : ℝ
  b : ℝ
  c : ℝ
  w : ℝ
  i : ℝ
  d : ℝ
  x : ℝ
  y : ℝ
  h : ℝ
  j : ℝ
  l : ℝ
  K : ℝ
  N : ℝ
  Δ : ℝ
  s1 : 1 < s
  zp : 0 < z
  bi : b < i
  ia : i < 1-z
  wp : 0 < w
  wc : w < c
  cb : c < b
  lp : 0 < l
  lj : l < j
  jh : j < h
  hy : h < y
  yK : y < K
  Kx : K < x
  xd : x < d
  lN : l ≤ N
  Dp : 1/s < Δ
  D1 : Δ < 1

namespace Geometry

variable (G : Geometry)

def a := 1-G.z
def p := 1-1/G.s
def q := G.b*(G.s-1)/(G.z*(G.s-G.b))
def J := 1/(1+G.y)
def t := 1/(1+G.d)
def m0 := G.Δ/(1-G.a*G.Δ)
def l₀ := G.b+(1-G.b)*G.J
def u := G.b+(1-G.b)*G.t
def H := G.q*G.l₀/G.u
def δ := G.t/G.u
def m := G.b/G.u
def v := G.t/G.J
def k := (1+G.x)*G.t
def V := G.w/(G.b*(1-G.w))
def U := G.c/(1-G.c)
def F := G.U/G.b
def alpha := 1-(G.i-G.w)*G.y/(1+G.w*G.y)
def rate (v : ℝ) := (1-v)/G.z*((G.s-G.a)/(G.s-v))*
  ((1 + v * G.h) / (1 + G.a * G.h)) * ((1 + G.a * G.d) / (1 + v * G.d))
def μ := (G.a-G.b*G.rate G.b)/(G.a-G.b)
def L := (G.d+G.y+(G.a+G.b)*G.d*G.y)/((1+G.b*G.d)*(1+G.b*G.y))

theorem sp : 0 < G.s := zero_lt_one.trans G.s1
theorem z1 : G.z < 1 := by linarith only [G.ia,G.bi,G.wp,G.wc,G.cb]
theorem bp : 0 < G.b := G.wp.trans (G.wc.trans G.cb)
theorem ip : 0 < G.i := G.bp.trans G.bi
theorem ap : 0 < G.a := G.ip.trans G.ia
theorem ba : G.b < G.a := G.bi.trans G.ia
theorem a1 : G.a < 1 := sub_lt_self _ G.zp
theorem i1 : G.i < 1 := G.ia.trans G.a1
theorem b1 : G.b < 1 := G.bi.trans G.i1
theorem c1 : G.c < 1 := G.cb.trans G.b1
theorem w1 : G.w < 1 := G.wc.trans G.c1
theorem wb : G.w < G.b := G.wc.trans G.cb
theorem cp : 0 < G.c := G.wp.trans G.wc
theorem wa : G.w < G.a := G.wb.trans G.ba
theorem wi : G.w < G.i := G.wb.trans G.bi
theorem jp : 0 < G.j := G.lp.trans G.lj
theorem hp : 0 < G.h := G.jp.trans G.jh
theorem yp : 0 < G.y := G.hp.trans G.hy
theorem Kp : 0 < G.K := G.yp.trans G.yK
theorem xp : 0 < G.x := G.Kp.trans G.Kx
theorem dp : 0 < G.d := G.xp.trans G.xd
theorem Np : 0 < G.N := G.lp.trans_le G.lN
theorem yx : G.y < G.x := G.yK.trans G.Kx
theorem yd : G.y < G.d := G.yx.trans G.xd
theorem bs : G.b < G.s := G.b1.trans G.s1
theorem as' : G.a < G.s := G.a1.trans G.s1
theorem ws : G.w < G.s := G.wb.trans G.bs
theorem pp : 0 < G.p := sub_pos.mpr ((div_lt_one G.sp).mpr G.s1)
theorem p1 : G.p < 1 := sub_lt_self _ (one_div_pos.mpr G.sp)
theorem qp : 0 < G.q := div_pos (mul_pos G.bp (sub_pos.mpr G.s1))
  (mul_pos G.zp (sub_pos.mpr G.bs))
theorem Δp : 0 < G.Δ := (one_div_pos.mpr G.sp).trans G.Dp
theorem az : G.a + G.z = 1 := sub_add_cancel _ _
theorem tpos : 0 < G.t := one_div_pos.mpr (add_pos zero_lt_one G.dp)
theorem Jpos : 0 < G.J := one_div_pos.mpr (add_pos zero_lt_one G.yp)
theorem tj : G.t < G.J := one_div_lt_one_div_of_lt (add_pos zero_lt_one G.yp)
  (add_lt_add_right G.yd _)
theorem J1 : G.J < 1 := (div_lt_one (add_pos zero_lt_one G.yp)).mpr
  (lt_add_of_pos_right _ G.yp)
theorem up : 0 < G.u := add_pos G.bp (mul_pos (sub_pos.mpr G.b1) G.tpos)
theorem lp' : 0 < G.l₀ := add_pos G.bp (mul_pos (sub_pos.mpr G.b1) G.Jpos)
theorem Hp : 0 < G.H := div_pos (mul_pos G.qp G.lp') G.up
theorem mp : 0 < G.m := div_pos G.bp G.up
theorem δp : 0 < G.δ := div_pos G.tpos G.up
theorem Up : 0 < G.U := div_pos G.cp (sub_pos.mpr G.c1)
theorem Fp : 0 < G.F := div_pos G.Up G.bp
theorem Vp : 0 < G.V := div_pos G.wp (mul_pos G.bp (sub_pos.mpr G.w1))

end Geometry

/-- Necessary conditions proved at the first four positions. -/
structure Early (G : Geometry) : Prop where
  price : G.L < G.m0
  chord : G.b/G.a * G.rate G.b * ((G.b-G.w)/(G.a-G.w)) < (G.b-G.c)/(G.a-G.c)
  toll : (G.i-G.w)*(G.a-G.c)*(G.w/G.a*G.rate G.w)/((G.c-G.w)*(G.a-G.w)) <
    1-(G.i-G.w)*(G.K/(1+G.w*G.K)+G.N/(1+G.w*G.N))

end
end SPR.N9.Wide
