import SPR.N8.Certificate.Grid

/-!
# Dimensionless necessary conditions for 011234466

The five split coordinates are the first odd distance i, the second
contact distance b, the reciprocal J, the relative distance d and H.
No lower cutoff on i is assumed.
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

structure Model where
  i : ℝ
  b : ℝ
  J : ℝ
  d : ℝ
  H : ℝ
  t : ℝ
  z : ℝ
  w : ℝ
  h : ℝ
  V : ℝ
  F : ℝ
  P : ℝ
  g : ℝ
  k : ℝ
  bp : 0 < b
  bi : b < i
  iz : i < 1-z
  zp : 0 < z
  zb : z < b
  tp : 0 < t
  tj : t < J
  j1 : J < 1
  dp : 0 < d
  d1 : d < 1
  hp : 0 < h
  Hp : 0 < H
  hH : h+H < 1
  wp : 0 < w
  wb : w < b
  fp : 0 < F
  pp : 0 < P
  kp : 0 < k
  k1 : k < 1
  kP : k < P
  vP : t/J < P
  Pv : P ≤ 1+t/J
  gp : 0 < g
  te : t * (1-(1-b)*d) = b*d
  we : w * (1+b*V) = b*V
  vp : 0 < V
  v2 : V ≤ 2
  F1 : F ≤ 1/(1-b)

namespace Model

variable (A : Model)

def m := 1-(1-A.b)*A.d
def l := 1-(1-A.b)*(1-A.J)
def u := 1-(1-A.b)*(1-A.t)
def v := A.t/A.J
def rho := A.i/A.b
def alpha := 1-(A.i-A.w)*(1-A.J)/(A.J+A.w*(1-A.J))
def theta := (1-A.w/A.i)*(1+A.w*(1-A.J)/A.J)
def dB := ((1+A.l)^2-(max 0 (1-2*A.b-A.l))^2)/4
def psi := max 0 (2*A.P+A.t/A.i-(1+3*A.t))
def j := 1-2*A.v/3
def left := 2+A.j-(1+A.j)*(2*A.P/3)
def right := 9*A.theta*(1-2*A.t/3)^5*(1+2*A.d/(3*A.m*A.F))*(1+A.j)^2

theorem ip : 0 < A.i := A.bp.trans A.bi
theorem i1 : A.i < 1 := A.iz.trans (sub_lt_self _ A.zp)
theorem b1 : A.b < 1 := A.bi.trans A.i1
theorem jp : 0 < A.J := A.tp.trans A.tj
theorem one : A.t < 1 := A.tj.trans A.j1
theorem H1 : A.H < 1 := by linarith only [A.hH,A.hp]
theorem h1 : A.h < 1 := by linarith only [A.hH,A.Hp]
theorem rm : 1 < A.rho := (one_lt_div A.bp).mpr A.bi
theorem wi : A.w < A.i := A.wb.trans A.bi
theorem vm : A.v < 1 := (div_lt_one A.jp).mpr A.tj
theorem vv : 0 < A.v := div_pos A.tp A.jp
theorem mp : 0 < A.m := by
  unfold m
  linarith only [A.d1,mul_pos A.bp A.dp]
theorem m1 : A.m ≤ 1 := sub_le_self _ (mul_pos (sub_pos.mpr A.b1) A.dp).le
theorem bl : A.b < A.l := by unfold l; linarith only [mul_pos (sub_pos.mpr A.b1) A.jp]
theorem lp : 0 < A.l := A.bp.trans A.bl
theorem ap : 0 < A.j := by unfold j; linarith only [A.vm]
theorem a1 : A.j ≤ 1 := by unfold j; linarith only [A.vv]
theorem wp' : 0 < 1 - A.w / A.i := sub_pos.mpr ((div_lt_one A.ip).mpr A.wi)
theorem y : 0 < 1 - A.J := sub_pos.mpr A.j1
theorem th : 0 < A.theta := mul_pos A.wp'
  (add_pos zero_lt_one (div_pos (mul_pos A.wp A.y) A.jp))

end Model

end
end SPR.N8.Price44
