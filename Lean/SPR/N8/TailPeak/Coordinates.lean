import SPR.N8.TailPeak.Point

/-!
# Reciprocal distances and the two parameters of the quadratic
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def J := P.t/(P.t-P.τ)
def R := P.t/(P.t-P.r)
def C := P.t/(P.t-P.c)
def H := P.t/(P.t-P.s)
def I := P.t/(P.t-P.d)
def B := P.t/(P.t-P.x)
def A := P.t/(P.t-P.y)
def p₀ := P.t/(P.t-P.h)
def G := P.t/(P.t-P.j)
def ℓ := P.t/(P.l-P.t)
def e := P.p₀-P.A
def α := P.t*(P.t-P.L.m)/P.L.val P.t
def β := P.t^2/P.L.val P.t
def gap := P.I-P.H+P.C-P.R
def first := 4+P.C+P.I
def second := 4+P.C^2+P.I^2
def slope := 2*(P.A+P.B+P.J+P.α)-P.first
def curve := P.slope^2-2*(P.A^2+P.B^2+P.J^2+2*P.α^2-P.β)+P.second

theorem Jp : 1 < P.J :=
  (one_lt_div (sub_pos.mpr P.τt)).mpr (sub_lt_self _ P.τp)
theorem JR : P.J < P.R := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.rt)
  (sub_lt_sub_left (P.τr) _)
theorem RC : P.R < P.C := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.ct)
  (sub_lt_sub_left (P.ra.trans P.ac) _)
theorem CH : P.C < P.H := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.st)
  (sub_lt_sub_left (P.cs) _)
theorem HI : P.H < P.I := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.dt)
  (sub_lt_sub_left (P.sv.trans P.vd) _)
theorem IB : P.I < P.B := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.xt)
  (sub_lt_sub_left (P.dx) _)
theorem BA : P.B < P.A := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.yt)
  (sub_lt_sub_left (P.xy) _)
theorem Ap₀ : P.A < P.p₀ := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.ht)
  (sub_lt_sub_left (P.yh) _)
theorem p₀G : P.p₀ < P.G := div_lt_div_of_pos_left P.pos (sub_pos.mpr P.jt)
  (sub_lt_sub_left (P.hj) _)
theorem Ap : 1 < P.A := (((((P.Jp.trans P.JR).trans P.RC).trans P.CH).trans P.HI).trans
  P.IB).trans P.BA
theorem ep : 0 < P.e := sub_pos.mpr P.Ap₀
theorem ℓp : 0 < P.ℓ := div_pos P.pos (sub_pos.mpr P.tl)
theorem βp : 0 < P.β := div_pos (sq_pos_of_pos P.pos) P.lp
theorem gap_p : 0 < P.gap := by unfold gap; linarith only [P.HI,P.RC]
theorem gap_b : P.gap < P.B - 1 := by unfold gap; linarith only [P.IB,P.CH,P.JR,P.Jp]

end Point

end
end SPR.N8.TailPeak
