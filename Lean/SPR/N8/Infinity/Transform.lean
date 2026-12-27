import SPR.N8.Infinity.Model

/-!
# Homogeneous evaluation of the three seventh-degree expressions

Each linear factor is scaled at v. The common value at v then cancels
from all comparisons. Working with homogeneous pairs includes i and v
without a limiting argument.
-/

namespace SPR.N8.Infinity

open Polynomial

noncomputable section

/-- A value after multiplication by the nth power of the common denominator.
The last two arguments are the scale and the transformed factor. -/
def Form (z : ℝ) (n : ℕ) (f a b : ℝ) : Prop := z^n * f = a * b

namespace Form

variable {z f g a b c d : ℝ} {n m : ℕ}

theorem mul (hf : Form z n f a b) (hg : Form z m g c d) :
    Form z (n + m) (f * g) (a * c) (b * d) := by
  rw [Form,pow_add,mul_mul_mul_comm _ _ f g,show z^n*f = _ from hf,
    show z^m*g = _ from hg,mul_mul_mul_comm]

theorem sq (hf : Form z n f a b) : Form z (n + n) (f ^ 2) (a ^ 2) (b ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem flip (hf : Form z n f a b) : Form z n (-f) (-a) b := by
  rw [Form,mul_neg,neg_mul,show z^n*f = _ from hf]

end Form

namespace Layout

variable (L : Layout) {x y : ℝ}

theorem lin (he : x + y ≠ 0) {z : ℝ} (hz : z ≠ L.v) :
    Form (x + y) 1 (L.atXY x y - z) (L.v - z) (x + L.χ z * y) := by
  rw [Form,pow_one,L.linear _ _ he hz,mul_div_cancel₀ _ he]

theorem revlin (he : x + y ≠ 0) {z : ℝ} (hz : z ≠ L.v) :
    Form (x + y) 1 (z - L.atXY x y) (z - L.v) (x + L.χ z * y) := by
  simpa only [neg_sub] using (L.lin he hz).flip

/-- The last three true roots give the same transformed lower endpoint
in the two comparisons. -/
def fourth (c : Chart) (x y : ℝ) :=
  (x + c.l * y) * (x - c.A * y) * (x + c.R * y) * (x + c.C * y)

/-- The whole second cubic in projective coordinates. -/
def third (c : Chart) (x y : ℝ) := (x-c.P*y)*(x+c.Q*y)*(x+c.T*y)

theorem lower (he : x + y ≠ 0) :
    Form (x + y) 4 (L.t (L.atXY x y)) (L.t L.v) (fourth L.chart x y) := by
  have hl := L.lin he ((L.la.trans L.ai).trans L.iv).ne
  have hm := L.revlin he ((L.mc.trans L.cp).trans L.pv).ne
  have hr := L.revlin he ((L.vq.trans L.qf).trans L.fr).ne'
  have hc := L.revlin he (L.vr.trans L.rk).ne'
  rw [fourth,show L.chart.A = -L.χ L.m from rfl,neg_mul,sub_neg_eq_add]
  exact ((hl.mul hm).mul hr).mul hc

theorem second (he : x + y ≠ 0) :
    Form (x + y) 3 (L.h (L.atXY x y)) (L.h L.v) (third L.chart x y) := by
  have hp := L.revlin he L.pv.ne
  have hq := L.revlin he L.vq.ne'
  have ht := L.revlin he (L.vr.trans L.rt).ne'
  rw [third,show L.chart.P = -L.χ L.p from rfl,neg_mul,sub_neg_eq_add]
  exact (hp.mul hq).mul ht

end Layout

namespace Model

open Layout

variable (M : Model) {x y : ℝ}

/-- The lower spectrum with three double roots. -/
def L₀ (x y : ℝ) :=
  (x + M.chart.g * y) ^ 2 * (x + M.chart.F * y) ^ 2 * (x + M.chart.H * y) ^ 2 * (x + M.β * y)

/-- The lower spectrum with two double roots. -/
def L₁ (x y : ℝ) :=
  (x - M.chart.Y * y) ^ 2 * (x - M.chart.Z * y) ^ 2 *
    ((x + M.γ * y) * (x ^ 2 + 2 * M.n * x * y + M.N * y ^ 2))

theorem transform₀ (he : x + y ≠ 0) :
    (x + y) ^ 7 * M.lo (M.atXY x y) = M.lo M.v * M.L₀ x y := by
  have ha := (M.lin he (M.ai.trans M.iv).ne).sq
  have hf := (M.lin he (M.vq.trans M.qf).ne').sq
  have hs := (M.lin he M.vs.ne').sq
  have hu : Form (x+y) 1 (M.U.eval (M.atXY x y)) (M.U.eval M.v) (x+M.β*y) := by
    rw [Form,pow_one,M.affine _ _ he]
  rw [M.low,M.low M.v]
  exact ((ha.mul hf).mul hs).mul hu

theorem transform₁ (he : x + y ≠ 0) :
    (x + y) ^ 7 * M.hi (M.atXY x y) = M.lo M.v * M.L₁ x y := by
  have hb := (M.lin he ((M.bm.trans M.mc).trans (M.cp.trans M.pv)).ne).sq
  have hc := (M.lin he (M.cp.trans M.pv).ne).sq
  have hv : Form (x+y) 3 (M.V.eval (M.atXY x y)) (M.V.eval M.v)
      ((x+M.γ*y)*(x^2+2*M.n*x*y+M.N*y^2)) := by
    rw [Form,M.cubic _ _ he,mul_assoc]
  rw [← M.share_v,M.high,M.high M.v,L₁,show M.chart.Y = -M.χ M.b from rfl,
    show M.chart.Z = -M.χ M.c from rfl,neg_mul,neg_mul,sub_neg_eq_add,sub_neg_eq_add]
  exact (hb.mul hc).mul hv

theorem transform_mid (he : x + y ≠ 0) :
    (x + y) ^ 7 * (M.M * (M.h (M.atXY x y) * M.t (M.atXY x y))) =
    M.lo M.v * (third M.chart x y * fourth M.chart x y) := by
  rw [M.at_v,mul_left_comm _ M.M,mul_assoc M.M]
  exact congrArg (M.M * ·) ((M.second he).mul (M.lower he) :
    (x+y)^(3+4) * _ = _)

end Model

end
end SPR.N8.Infinity
