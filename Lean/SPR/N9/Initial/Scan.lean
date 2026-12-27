import SPR.N9.Slant.Negative

/-!
# Restoring the scale v and the dimensionless distance v over v−u
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Scan

open Slant (Axis)

variable {B : Data} (F : Axis B)


def x := F.x / F.t
def n := F.n / F.t
def s := F.s / F.t
def c := F.C / F.t
def a := F.A / F.t
def k := F.k / F.t
def K := F.K / F.t
def T := 1 / (F.h * F.t)
def y := 1 - F.h * F.t
def p := F.ν / F.t + 1

theorem ratio {w : ℝ} (h : 0 < w) : (F.ξ / w) / F.t = B.v / w := by
  have := B.vpos
  have := F.pos
  unfold Slant.Axis.t
  field_simp

theorem amount : s F = 2 * B.v * (B.v - B.L.m) / B.L.val B.v := by
  have := F.pos
  have := B.vpos
  have := F.lp
  unfold s Slant.Axis.s Slant.Axis.t
  field_simp

theorem xp : 0 < x F := div_pos F.xp F.tp
theorem cp : 0 < c F := div_pos ((F.tp.trans F.tA).trans F.AC) F.tp
theorem tp : 0 < T F := div_pos zero_lt_one (mul_pos F.hp F.tp)

theorem ct : c F < T F := by
  unfold c T
  rw [div_lt_div_iff₀ F.tp (mul_pos F.hp F.tp)]
  linarith only [mul_lt_mul_of_pos_right F.Ch F.tp]

theorem displacement : y F = B.u / B.v := by
  have := B.vpos
  have := F.pos
  unfold y Slant.Axis.h Slant.Axis.t
  field_simp
  ring

theorem yy : T F * (1 - y F) = 1 := by
  rw [T,y,sub_sub_cancel,div_mul_cancel₀ _ (mul_pos F.hp F.tp).ne']

theorem slope : K F + k F = 2 * n F + 2 * x F + c F - 2 * a F - s F + p F := by
  have h := F.sum
  rw [Slope.M,F.delta_eq,Slant.Axis.i,Slant.Axis.b] at h
  have := F.tp
  unfold K k c a s p n x
  field_simp
  linarith only [h]

end Scan

end
end SPR.N9.Initial

