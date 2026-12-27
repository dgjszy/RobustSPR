import SPR.N9.Slant.Shift

/-!
# The same five normalized masses on both sides of the scaling point
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)


def p (B : Data) (j : ℕ) := B.D.coeff j * B.v ^ j / B.D.eval B.v

theorem pos_p (B : Data) (j : ℕ) : 0 ≤ p B j :=
  div_nonneg (mul_nonneg (B.dw.coeff j) (pow_nonneg B.vpos.le _)) (B.dw.pos _ B.vpos).le

def normalized (t z : ℝ) (B : Data) :=
  p B 0 + p B 1 * (1 + t * z) + p B 2 * (1 + t * z) ^ 2 + p B 3 * (1 + t * z) ^ 3 +
    p B 4 * (1 + t * z) ^ 4

theorem width (z : ℝ) : B.D.eval (F.point z) = B.D.eval B.v * normalized F.t z B := by
  have he : F.point z = B.v * (1 + F.t * z) := by
    unfold point t
    have := B.vpos
    field_simp
  rw [eval_eq_sum_range' (x := F.point z) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,he,normalized,p]
  have hw := B.dw.pos _ B.vpos
  field_simp
  ring

theorem sum_p (B : Data) : p B 0 + p B 1 + p B 2 + p B 3 + p B 4 = 1 := by
  have := B.dw.pos _ B.vpos
  unfold p
  field_simp
  rw [eval_eq_sum_range' (x := B.v) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)]
  simp [Finset.sum_range_succ]
  ring

theorem th' : F.h * F.t < 1 := by linarith only [F.th]

def c₀ := p B 0 / (1 - F.h * F.t)
def ν := F.t * (-p B 0 + p B 2 + 2 * p B 3 + 3 * p B 4)
def β := F.t ^ 2 * (F.c₀ + p B 3 + (3 - F.h * F.t) * p B 4)
def d₀ := F.t ^ 3 * F.c₀
def d₃ := F.t ^ 3 * p B 4
def D (z : ℝ) :=
  (1 + F.t * z) * (1 + F.ν * z + F.β * z ^ 2 + F.d₃ * z ^ 2 * (z + F.h)) - F.d₀ * z ^ 2 * (z + F.h)

theorem constant : F.c₀ * (1 - F.h * F.t) = p B 0 :=
  div_mul_cancel₀ _ (sub_pos.mpr F.th').ne'

theorem dp (z : ℝ) : B.D.eval (F.point z) = B.D.eval B.v * F.D z := by
  rw [F.width]
  congr 1
  unfold normalized D ν β d₃ d₀
  have hp := sum_p B
  have hc := F.constant
  linear_combination (1 + F.t * z) * hp - F.t ^ 2 * z ^ 2 * hc

end Axis

end
end SPR.N9.Slant

