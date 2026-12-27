import SPR.N8.Five.Roots

/-!
# Parameters of the comparison with contact values retained
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

/-- The fast branch transfers one power of t from both spectra into
their common divisor. -/
structure Meter where
  m : ℝ
  p : ℝ
  x : ℝ
  Ω : ℝ
  n : ℝ
  fast : Bool
  xp : 0 < x
  xm : x < m
  mp : m < p
  xo : x < Ω
  op : Ω < p
  nn : -1 ≤ n
  n3 : n ≤ 3

namespace Meter

variable (T : Meter)

def z := T.m/T.p
def χ := (T.m-T.x)/(T.p-T.x)
def gap := T.p-T.Ω
def l := T.gap/T.p
def N := if T.fast then T.n-1 else T.n
def k := 2-T.N
def c := if T.fast then 1+T.k*(1-T.z) else 1+T.k*(1-T.z)/T.z
def d := if T.fast then 2*T.c-T.k/T.z else T.N+T.k*(1-T.z)/T.z
def weight := 2-T.N*T.l

theorem mh : 0 < T.m := T.xp.trans T.xm
theorem ph : 0 < T.p := T.mh.trans T.mp
theorem op' : 0 < T.Ω := T.xp.trans T.xo
theorem zp : 0 < T.z := div_pos T.mh T.ph
theorem z1 : T.z < 1 := (div_lt_one T.ph).mpr T.mp
theorem gp : 0 < T.gap := sub_pos.mpr T.op
theorem lp : 0 < T.l := div_pos T.gp T.ph
theorem l1 : T.l < 1 := (div_lt_one T.ph).mpr (sub_lt_self _ T.op')
theorem xp' : T.x < T.p := T.xm.trans T.mp
theorem cp : 0 < T.χ := div_pos (sub_pos.mpr T.xm) (sub_pos.mpr T.xp')
theorem cz : T.χ < T.z := by
  rw [χ,z,div_lt_div_iff₀ (sub_pos.mpr T.xp') T.ph]
  linarith only [mul_pos T.xp (sub_pos.mpr T.mp)]
theorem zeq : T.z * T.p = T.m := div_mul_cancel₀ _ T.ph.ne'
theorem leq : T.l * T.p = T.gap := div_mul_cancel₀ _ T.ph.ne'

end Meter

end
end SPR.N8.Tail56
