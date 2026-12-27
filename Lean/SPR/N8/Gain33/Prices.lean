import SPR.N8.GainTables33.Formula
import SPR.N8.Intersection.Normalize

/-!
# Prices and pole of the pivot at π comparison
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

/-- The five normalized distances. Only the last pole distance is
unbounded above at fixed z, D, u. -/
structure Scene where
  z : ℝ
  D : ℝ
  t : ℝ
  u : ℝ
  m : ℝ

namespace Scene

variable (B : Scene)

def n := 1 + B.z
def E := B.z + B.m
def C := B.z + B.D
def δ := B.n + B.D
def L := B.D + B.t
def U := B.n + B.u
def s := B.m / (B.n + B.m)
def f := B.n ^ 2 + B.n + 1
def k := B.f * (B.n + 2 * B.z * B.u + 2 * B.u ^ 2)
def den := (B.n + 2) * B.U * (B.n * B.δ + 2 * B.u * (B.δ + B.z))

/-- Discounted price extracted from the seventh reading. -/
def j := B.k / (B.z * B.den)

/-- Lower slope required in the three ranges of the odd gap. -/
def price :=
  if 1 ≤ (B.n + 1) * B.D then B.C * B.f / (B.z * ((2 * B.n + 1) * B.δ))
  else if B.z < 1 / 3 then B.C / (B.z * (4 * B.D))
  else 1 / B.C

def ν := (1 - 1 / B.n + B.D * B.j) / B.E

/-- Masses at an auxiliary pole, whose distance g can be decreased
on the chart meeting z + s = 1. -/
def R (g : ℝ) := (B.E - g) * (1 + B.ν * B.L) / (B.L + g)
def S (g : ℝ) := (B.E + B.L) * (1 - B.ν * g) / (B.L + g)
def I (g : ℝ) := B.R g * B.L * (1 - g / B.U) / (B.D + g)
def J (g : ℝ) := B.S g * g * (1 + B.L / B.U) / B.t
def Z (g : ℝ) := B.j * (B.L + g)

/-- Physical short range before selecting the auxiliary pole. -/
structure Valid : Prop where
  zp : 0 < B.z
  dp : 0 < B.D
  tp : 0 < B.t
  up : 0 ≤ B.u
  mp : 0 < B.m
  m1 : B.m < 1
  ds : B.s < B.D
  short : B.C < 1

/-- The strict square root inequality supplied by the crossing lemma. -/
structure Clash (g : ℝ) : Prop where
  gp : 0 < g
  gz : g < B.z
  rp : 0 < B.R g
  sp : 0 < B.S g
  root : Real.sqrt (B.J g) + Real.sqrt (B.Z g) < Real.sqrt (B.I g)

namespace Valid

variable {B} (H : B.Valid)
include H

theorem np : 0 < B.n := add_pos one_pos H.zp
theorem ep : 0 < B.E := add_pos H.zp H.mp
theorem cp : 0 < B.C := add_pos H.zp H.dp
theorem lp : 0 < B.L := add_pos H.dp H.tp
theorem δp : 0 < B.δ := add_pos H.np H.dp
theorem Up : 0 < B.U := add_pos_of_pos_of_nonneg H.np H.up
theorem fp : 0 < B.f := add_pos (add_pos (sq_pos_of_pos H.np) H.np) one_pos
theorem kp : 0 < B.k :=
  mul_pos H.fp (by
    have hn := H.np
    have hz := H.zp
    have hu := H.up
    positivity)
theorem denp : 0 < B.den :=
  mul_pos (mul_pos (add_pos H.np (by norm_num)) H.Up) (add_pos_of_pos_of_nonneg (mul_pos H.np H.δp)
    (mul_nonneg (mul_nonneg (by norm_num) H.up) (add_pos H.δp H.zp).le))
theorem jp : 0 < B.j :=
  div_pos H.kp (mul_pos H.zp H.denp)
theorem n1 : 1 < B.n := lt_add_of_pos_right _ H.zp
theorem νp : 0 < B.ν :=
  div_pos (add_pos (sub_pos.mpr ((div_lt_one H.np).mpr H.n1)) (mul_pos H.dp H.jp)) H.ep

theorem balance {g : ℝ} (hg : 0 < g) : B.R g = B.S g - 1 / B.n + B.D * B.j := by
  have e : B.ν * B.E = 1 - 1 / B.n + B.D * B.j := div_mul_cancel₀ _ H.ep.ne'
  have h : B.R g - B.S g = B.ν * B.E - 1 := by
    rw [R, S, ← sub_div, div_eq_iff (add_pos H.lp hg).ne']
    ring
  linarith only [e, h]

end Valid
end Scene

end
end SPR.N8.Gain33
