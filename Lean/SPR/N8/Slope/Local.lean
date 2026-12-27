import SPR.N8.Slope.Origin

/-!
# Scaled spectral factors at the two nodes
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

def V (z : ℝ) := (1-F.n*z)*(1-F.x*z)
def T (z : ℝ) := (1+F.t*z)*(1+F.C*z)*(1-F.k*z)*(1-F.K*z)
def R₀ (z : ℝ) := (1+F.A*z)^2*(1+F.s*z+F.r*z^2)
def e := F.t-F.b

theorem th : 0 < 1 - F.t * F.h :=
  sub_pos.mpr ((mul_lt_mul_of_pos_right F.t1 F.hp).trans (by simpa using F.h1 : 1 * F.h < 1))

theorem eh : 0 < 1 - (F.t + F.e) * F.h := by
  unfold e b
  linarith only [F.Ch,mul_lt_mul_of_pos_right F.tA F.hp]

theorem g : 0 < F.s - F.t + F.w := by
  have ha := mul_pos F.hp (add_pos (div_pos (sq_pos_of_pos F.pos) F.lp)
    (mul_pos F.tp F.wp))
  change 0 < F.h*(F.r+F.t*F.w) at ha
  linarith only [F.lower,ha]

theorem atU (hq : B.L.m ^ 2 ≤ B.L.p) :
    (1 - F.s * F.h / 2) ^ 2 ≤ 1 - F.s * F.h + F.r * F.h ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right (F.disc hq) (sq_nonneg F.h)]

theorem atL (hq : B.L.m ^ 2 ≤ B.L.p) :
    (F.w + F.s / 2) ^ 2 ≤ F.w ^ 2 + F.s * F.w + F.r := by
  linarith only [F.disc hq]

end Axis

end
end SPR.N8.Slope
