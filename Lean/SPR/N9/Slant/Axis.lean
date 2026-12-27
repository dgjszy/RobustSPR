import SPR.N9.Slant.Scalar
import SPR.N9.Spur.Window

/-!
# The physical project scaled at the later central mark
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


/-- The project and all four of its bracketed roots are retained. -/
structure Axis (B : Data) where
  I : Interp B
  P : Project I
  R : Coordinates P

namespace Axis

variable {B : Data} (F : Axis B)

def ξ := B.v - F.I.β
def h := (B.v - B.u) / F.ξ
def t := F.ξ / B.v
def A := F.ξ / (B.v - B.τ)
def C := F.ξ / (B.v - B.c)
def w := F.ξ / (B.l - B.v)
def k := F.ξ / (B.j - B.v)
def x := F.ξ / (B.y - B.v)
def n := F.ξ / (B.x - B.v)
def K := F.ξ / (B.d - B.v)
def s := 2 * F.ξ * (B.v - B.L.m) / B.L.val B.v
def r := F.ξ ^ 2 / B.L.val B.v
def b := 2 * F.A - F.C
def i := F.s + F.b - F.t

theorem pos : 0 < F.ξ := sub_pos.mpr F.I.bv
theorem hp : 0 < F.h := div_pos (sub_pos.mpr B.uv) F.pos
theorem h1 : F.h < 1 := (div_lt_one F.pos).mpr (sub_lt_sub_left F.I.bu _)
theorem tp : 0 < F.t := div_pos F.pos B.vpos
theorem t1 : F.t < 1 := (div_lt_one B.vpos).mpr (sub_lt_self _ F.I.bp)
theorem tA : F.t < F.A :=
  div_lt_div_of_pos_left F.pos (sub_pos.mpr B.τv) (sub_lt_self _ B.τp)
theorem AC : F.A < F.C :=
  div_lt_div_of_pos_left F.pos (sub_pos.mpr B.cv) (sub_lt_sub_left B.τc _)
theorem Ch : F.C * F.h < 1 := by
  rw [C,h,mul_comm,div_mul_div_cancel₀ F.pos.ne',div_lt_one (sub_pos.mpr B.cv)]
  exact sub_lt_sub_left B.cu _
theorem wp : 0 < F.w := div_pos F.pos (sub_pos.mpr B.vl)
theorem wk : F.w < F.k :=
  div_lt_div_of_pos_left F.pos (sub_pos.mpr B.vj) (sub_lt_sub_right B.jl _)
theorem kx : F.k < F.x :=
  div_lt_div_of_pos_left F.pos (sub_pos.mpr B.vy) (sub_lt_sub_right B.yj _)
theorem xn : F.x < F.n :=
  div_lt_div_of_pos_left F.pos (sub_pos.mpr B.vx) (sub_lt_sub_right B.xy _)
theorem nK : F.n < F.K :=
  div_lt_div_of_pos_left F.pos (sub_pos.mpr B.vd) (sub_lt_sub_right B.dx _)

theorem kp : 0 < F.k := F.wp.trans F.wk
theorem xp : 0 < F.x := F.kp.trans F.kx
theorem np : 0 < F.n := F.xp.trans F.xn
include F in
theorem lp : 0 < B.L.val B.v := F.R.Lpos

end Axis

end
end SPR.N9.Slant

