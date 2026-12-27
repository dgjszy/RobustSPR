import Mathlib.Tactic

/-!
# A common projective coordinate for the two windows

The inverse map is (d y + c s z)/(y + s z). The contact coordinates
on the middle segment are uk and vk. A,B,I,P,L,R and O are unscaled,
while h,r,f absorb the scale s. N includes the early quadratic radius.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


/-- Ordered contacts and roots measured relative to the two interior poles. -/
structure Frame where
  B : ℝ
  P : ℝ
  A : ℝ
  I : ℝ
  O : ℝ
  L : ℝ
  R : ℝ
  s : ℝ
  k : ℝ
  u : ℝ
  a : ℝ
  v : ℝ
  h : ℝ
  r : ℝ
  f : ℝ
  bp : 0 < B
  bp' : B < P
  pa : P < A
  ai : A < I
  io : I < O
  ot : O < 1
  ltL : 1 < L
  ltR : 1 < R
  sp : 0 < s
  kp : 0 < k
  up : 0 < u
  ua : u < a
  av : a < v
  vt : v < 1
  sl : s * L < h
  sr : s * R < h
  hr : h < r
  rf : r < f
  ft : f < 1

namespace Frame

variable (F : Frame)

theorem PP : 0 < F.P := F.bp.trans F.bp'
theorem ba : F.B < F.A := F.bp'.trans F.pa
theorem AP : 0 < F.A := F.bp.trans F.ba
theorem IP : 0 < F.I := F.AP.trans F.ai
theorem OP : 0 < F.O := F.IP.trans F.io
theorem LP : 0 < F.L := zero_lt_one.trans F.ltL
theorem RP : 0 < F.R := zero_lt_one.trans F.ltR
theorem it : F.I < 1 := F.io.trans F.ot
theorem At : F.A < 1 := F.ai.trans F.it
theorem Pt : F.P < 1 := F.pa.trans F.At
theorem Bt : F.B < 1 := F.bp'.trans F.Pt
theorem ap : 0 < F.a := F.up.trans F.ua
theorem vp : 0 < F.v := F.ap.trans F.av
theorem at' : F.a < 1 := F.av.trans F.vt
theorem ut : F.u < 1 := F.ua.trans F.at'
theorem sh : F.s < F.h := (lt_mul_of_one_lt_right F.sp F.ltL).trans F.sl
theorem hp : 0 < F.h := F.sp.trans F.sh
theorem rp : 0 < F.r := F.hp.trans F.hr
theorem fp : 0 < F.f := F.rp.trans F.rf
theorem hf : F.h < F.f := F.hr.trans F.rf
theorem ht : F.h < 1 := F.hf.trans F.ft
theorem st : F.s < 1 := F.sh.trans F.ht
theorem rt : F.r < 1 := F.rf.trans F.ft

/-- Two transformed spectra and an upper bound on their difference. -/
def square (y z : ℝ) :=
  (y + F.s * F.A * z) ^ 2 * (y + F.s * F.B * z) ^ 2 * (y + F.f * z) ^ 2 * (y + F.h * z) ^ 2

def pair (y z : ℝ) :=
  (y - F.u * F.k * z) ^ 2 * (y - F.v * F.k * z) ^ 2

def ceiling (y z : ℝ) := F.pair y z*(y+F.s*z)^2*(y+F.h*z)^2

def bill (y z : ℝ) :=
  2 * (F.f + F.h + F.k * (1 + F.u * F.v)) * y * z * (y + F.h * z) * (y + F.s * z) ^ 5

def left (z : ℝ) :=
  (1 + F.s * F.I * z) * (1 - F.k * z) * (1 + z) * (1 + F.s * F.L * z)

def right (z : ℝ) :=
  (1 + F.s * F.P * z) * (1 - F.a * F.k * z) * (1 + F.r * z) * (1 + F.s * F.R * z)

def mass := F.I/F.A*(F.P/F.B)*F.L*F.R

end Frame

end
end SPR.N8.Horizontal
