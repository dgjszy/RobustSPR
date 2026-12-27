import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Growth between two positive readings

The logarithm is the real logarithm of the absolute value, so changing
the sign of a nonzero reading does not affect growth. Every application
of the product formula supplies the nonvanishing proofs explicitly.
-/

namespace SPR.N9.Ratio

open Polynomial

noncomputable section

/-- Change of log absolute value between the two readings. -/
def changeLog (a b : ℝ) : ℝ := Real.log b - Real.log a

/-- Contribution from a root at z. -/
def step (x y z : ℝ) : ℝ := changeLog (x-z) (y-z)

/-- Logarithmic growth of one polynomial. -/
def growth (x y : ℝ) (p : ℝ[X]) : ℝ := changeLog (p.eval x) (p.eval y)

variable {x y z t a b c d : ℝ} {p q : ℝ[X]}

theorem change_mul (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    changeLog (a*c) (b*d) = changeLog a b + changeLog c d := by
  rw [changeLog,Real.log_mul hb hd,Real.log_mul ha hc,changeLog,changeLog]
  ring

theorem change_neg (a b : ℝ) : changeLog (-a) (-b) = changeLog a b := by
  simp only [changeLog,Real.log_neg_eq_log]

theorem growth_mul (hp : p.eval x ≠ 0) (hp' : p.eval y ≠ 0)
    (hq : q.eval x ≠ 0) (hq' : q.eval y ≠ 0) :
    growth x y (p*q) = growth x y p + growth x y q := by
  simpa only [growth,eval_mul] using change_mul hp hp' hq hq'

theorem growth_sq (p : ℝ[X]) (x y : ℝ) :
    growth x y (p^2) = 2 * growth x y p := by
  simp only [growth,changeLog,eval_pow,Real.log_pow,Nat.cast_ofNat,mul_sub]

theorem growth_X (x y : ℝ) : growth x y X = step x y 0 := by
  simp [growth,step]

theorem change_nonneg (ha : 0 < a) (hab : a ≤ b) : 0 ≤ changeLog a b :=
  sub_nonneg.mpr (Real.log_le_log ha hab)

theorem change_lt (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b * c < d * a) : changeLog a b < changeLog c d := by
  have e := Real.log_lt_log (mul_pos hb hc) h
  rw [Real.log_mul hb.ne' hc.ne',Real.log_mul hd.ne' ha.ne'] at e
  unfold changeLog
  linarith

theorem step_pos (hxy : x < y) (h : z < x) : 0 < step x y z :=
  sub_pos.mpr (Real.log_lt_log (sub_pos.mpr h) (sub_lt_sub_right hxy z))

theorem step_neg (hxy : x < y) (h : y < z) : step x y z < 0 := by
  rw [step,← neg_sub z x,← neg_sub z y,change_neg]
  exact sub_neg.mpr (Real.log_lt_log (sub_pos.mpr h) (sub_lt_sub_left hxy z))

theorem step_left (hxy : x < y) (h : z < t) (ht : t < x) :
    step x y z < step x y t := by
  apply change_lt (sub_pos.mpr (h.trans ht)) (sub_pos.mpr ((h.trans ht).trans hxy))
    (sub_pos.mpr ht) (sub_pos.mpr (ht.trans hxy))
  linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)]

theorem step_right (hxy : x < y) (hz : y < z) (h : z < t) :
    step x y z < step x y t := by
  rw [step,step,← neg_sub z x,← neg_sub z y,← neg_sub t x,← neg_sub t y,change_neg,change_neg]
  apply change_lt (sub_pos.mpr (hxy.trans hz)) (sub_pos.mpr hz)
    (sub_pos.mpr ((hxy.trans hz).trans h)) (sub_pos.mpr (hz.trans h))
  linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)]

theorem step_middle (hz : x < z) (h : z < t) (ht : t < y) :
    step x y t < step x y z := by
  unfold step changeLog
  rw [← neg_sub t x,← neg_sub z x,Real.log_neg_eq_log,Real.log_neg_eq_log]
  exact sub_lt_sub (Real.log_lt_log (sub_pos.mpr ht) (sub_lt_sub_left h y))
    (Real.log_lt_log (sub_pos.mpr hz) (sub_lt_sub_right h x))

end
end SPR.N9.Ratio

