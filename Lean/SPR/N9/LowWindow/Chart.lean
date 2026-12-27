import SPR.N9.FirstSlope.Lower
import SPR.N9.Dyadic.Cost

/-!
# Normalized root data for the last regular word

Divide all abscissas by the second lower even root. The fixed and free
readings retain their common inverse gain. Only five coordinates will
be bisected, namely P, R, e, x and y.
-/

noncomputable section
namespace SPR.N9.LowWindow

/-- Ordered roots and the two actual charges. No contact abscissa is assumed nonzero. -/
structure Chart where
  r : ℝ
  R : ℝ
  c : ℝ
  η : ℝ
  e : ℝ
  P : ℝ
  s : ℝ
  L : ℝ
  I : ℝ
  h : ℝ
  K : ℝ
  k : ℝ
  μ : ℝ
  F : ℝ
  rp : 0 < r
  rR : r < R
  Rc : R < c
  cP : c < P
  Rη : R < η
  ηe : η < e
  eP : e < P
  Ps : P < s
  su : s < 1
  oneL : 1 < L
  oneI : 1 < I
  Lh : L < h
  LK : L < K
  Ih : I < h
  IK : I < K
  hk : h < k
  total : P + R < 1
  floor : 1 / 3 < μ
  paid : I < F

namespace Chart
variable (v : Chart)

def x := 1 / v.L
def H := v.h - v.L
def y := v.H / v.L
def n := (v.K - v.L) / v.L
def b := v.L / v.K
def N := v.K - v.P - v.R
def δ := 1 - v.P - v.R
def C := v.H * (v.h - v.I)
def D := v.H * (v.K - v.L)
def a := v.r + v.s - v.c
def θ := v.μ * (17 / 12)
def B := v.F * (v.μ * (v.L - v.R)) / (v.h - v.R)
def m := min 1 v.B
def U := (v.c - v.R) / (v.P - v.R)
def W := (v.c - v.r) / (1 - v.r)
def t := (v.s - v.e) / (1 - v.e)
def d := 1 - v.e * v.x
def G := (1 - v.r) * (1 - v.s) / ((1 - v.c) * (1 - v.e))
def V := 1 - v.s * v.x
def S := max 0 (1 - v.D / ((v.L - v.s) * (v.L - 1)))
def Q := (v.L - v.s) * v.S / (v.θ * v.N)
def pair := (Real.sqrt v.y + Real.sqrt v.n)^2

theorem Rp : 0 < v.R := v.rp.trans v.rR
theorem cp : 0 < v.c := v.Rp.trans v.Rc
theorem ep : 0 < v.e := v.Rp.trans (v.Rη.trans v.ηe)
theorem Pp : 0 < v.P := v.cp.trans v.cP
theorem sp : 0 < v.s := v.Pp.trans v.Ps
theorem Pu : v.P < 1 := v.Ps.trans v.su
theorem RP : v.R < v.P := v.Rc.trans v.cP
theorem Ru : v.R < 1 := v.RP.trans v.Pu
theorem ru : v.r < 1 := v.rR.trans v.Ru
theorem cu : v.c < 1 := v.cP.trans v.Pu
theorem eu : v.e < 1 := v.eP.trans v.Pu
theorem rc : v.r < v.c := v.rR.trans v.Rc
theorem cs : v.c < v.s := v.cP.trans v.Ps
theorem es : v.e < v.s := v.eP.trans v.Ps
theorem Lp : 0 < v.L := zero_lt_one.trans v.oneL
theorem Hp : 0 < v.H := sub_pos.mpr v.Lh
theorem hp : 0 < v.h := v.Lp.trans v.Lh
theorem Kp : 0 < v.K := v.Lp.trans v.LK
theorem xp : 0 < v.x := one_div_pos.mpr v.Lp
theorem xu : v.x < 1 := (div_lt_one v.Lp).mpr v.oneL
theorem yp : 0 < v.y := div_pos v.Hp v.Lp
theorem np : 0 < v.n := div_pos (sub_pos.mpr v.LK) v.Lp
theorem bp : 0 < v.b := div_pos v.Lp v.Kp
theorem bu : v.b < 1 := (div_lt_one v.Kp).mpr v.LK
theorem dp : 0 < v.d := sub_pos.mpr ((mul_lt_of_lt_one_left v.xp v.eu).trans v.xu)
theorem Vp : 0 < v.V := sub_pos.mpr ((mul_lt_of_lt_one_left v.xp v.su).trans v.xu)
theorem δp : 0 < v.δ := by unfold δ; linarith only [v.total]
theorem Np : 0 < v.N := by unfold N; linarith only [v.total,v.oneL,v.LK]
theorem Cp : 0 < v.C := mul_pos v.Hp (sub_pos.mpr v.Ih)
theorem Dp : 0 < v.D := mul_pos v.Hp (sub_pos.mpr v.LK)
theorem ap : 0 < v.a := by unfold a; linarith only [v.rp,v.cs]
theorem μp : 0 < v.μ := lt_trans (by norm_num) v.floor
theorem θp : 0 < v.θ := mul_pos v.μp (by norm_num)
theorem Fp : 0 < v.F := zero_lt_one.trans (v.oneI.trans v.paid)
theorem Bp : 0 < v.B := div_pos
  (mul_pos v.Fp (mul_pos v.μp (sub_pos.mpr (v.Ru.trans v.oneL))))
  (sub_pos.mpr (v.Ru.trans (v.oneL.trans v.Lh)))
theorem mp : 0 < v.m := lt_min one_pos v.Bp
theorem Up : 0 < v.U := div_pos (sub_pos.mpr v.Rc) (sub_pos.mpr v.RP)
theorem Uu : v.U < 1 := (div_lt_one (sub_pos.mpr v.RP)).mpr (sub_lt_sub_right v.cP _)
theorem Wp : 0 < v.W := div_pos (sub_pos.mpr v.rc) (sub_pos.mpr v.ru)
theorem Wu : v.W < 1 := (div_lt_one (sub_pos.mpr v.ru)).mpr (sub_lt_sub_right v.cu _)
theorem tp : 0 < v.t := div_pos (sub_pos.mpr v.es) (sub_pos.mpr v.eu)
theorem tu : v.t < 1 := (div_lt_one (sub_pos.mpr v.eu)).mpr (sub_lt_sub_right v.su _)
theorem Gp : 0 < v.G := div_pos (mul_pos (sub_pos.mpr v.ru) (sub_pos.mpr v.su))
  (mul_pos (sub_pos.mpr v.cu) (sub_pos.mpr v.eu))
theorem pairp : 0 < v.pair :=
  sq_pos_of_pos (add_pos (Real.sqrt_pos.mpr v.yp) (Real.sqrt_pos.mpr v.np))

end Chart
end SPR.N9.LowWindow
end
