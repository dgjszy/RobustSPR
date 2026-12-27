import SPR.N8.Projection445.TerminalCheap

/-!
# Dimensionless data at the last contact and the strict upper odd test interval
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth


open Scale44 Shared44 Projection445

/-- Distance parameter relative to the last contact. -/
def pole (v e : ℝ) := v / (e - v)

/-- Only one late position occurs. All readings and slopes refer to it. -/
structure Trace (P : Profile) where
  v : ℝ
  lv : P.G.l < v
  vj : v < P.G.j
  vN : v < P.G.N
  Ny : P.G.N < P.G.y
  slope : 1 + 2 * pole v P.G.y + 2 * pole v P.G.x - pole v P.G.d < pole v P.G.j
  atW : low P.G (-P.G.w) < low P.G (1 / v)
  window : ∀ t : ℝ, 1 / P.G.d ≤ t → t ≤ 1 / P.G.K → low P.G t < low P.G (1 / v)

namespace Trace

variable {P : Profile} (T : Trace P)

theorem vp : 0 < T.v := P.G.lp.trans T.lv
theorem vy : T.v < P.G.y := T.vj.trans (Shape.jp P.G)
theorem vx : T.v < P.G.x := T.vy.trans P.G.yx
theorem vd : T.v < P.G.d := T.vx.trans P.G.xd
theorem vK : T.v < P.G.K := T.vy.trans P.G.yK

def D := pole T.v P.G.d
def A := pole T.v P.G.y
def B := pole T.v P.G.x
def J := pole T.v P.G.j
def a := pole T.v P.G.N
def b := pole T.v P.G.K
def l := T.v / (1 + T.v)
def σ := P.G.i * T.v / (1 + P.G.i * T.v)
def z := 1 - P.G.l / T.v

theorem Dp : 0 < T.D := div_pos T.vp (sub_pos.mpr T.vd)
theorem DB : T.D < T.B := div_lt_div_of_pos_left T.vp (sub_pos.mpr T.vx)
  (sub_lt_sub_right P.G.xd _)
theorem Bb : T.B < T.b := div_lt_div_of_pos_left T.vp (sub_pos.mpr T.vK)
  (sub_lt_sub_right P.G.Kx _)
theorem bA : T.b < T.A := div_lt_div_of_pos_left T.vp (sub_pos.mpr T.vy)
  (sub_lt_sub_right P.G.yK _)
theorem Aa : T.A < T.a := div_lt_div_of_pos_left T.vp (sub_pos.mpr T.vN)
  (sub_lt_sub_right T.Ny _)
theorem Bp : 0 < T.B := T.Dp.trans T.DB
theorem bp : 0 < T.b := T.Bp.trans T.Bb
theorem Ap : 0 < T.A := T.bp.trans T.bA
theorem ap : 0 < T.a := T.Ap.trans T.Aa
theorem lp : 0 < T.l := div_pos T.vp (add_pos zero_lt_one T.vp)
theorem l1 : T.l < 1 :=
  (div_lt_one (add_pos zero_lt_one T.vp)).mpr (lt_add_of_pos_left _ zero_lt_one)
theorem zp : 0 < T.z := sub_pos.mpr ((div_lt_one T.vp).mpr T.lv)
theorem z1 : T.z < 1 := sub_lt_self _ (div_pos P.G.lp T.vp)
theorem σp : 0 < T.σ := div_pos (mul_pos P.G.ip T.vp)
  (add_pos zero_lt_one (mul_pos P.G.ip T.vp))
theorem σ1 : T.σ < 1 := (div_lt_one (add_pos zero_lt_one (mul_pos P.G.ip T.vp))).mpr
  (lt_add_of_pos_left _ zero_lt_one)

end Trace

end
end SPR.N8.Terminal445
