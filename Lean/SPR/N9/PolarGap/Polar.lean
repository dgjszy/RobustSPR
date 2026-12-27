import SPR.N9.PolarGap.Anchor
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# A quadratic cannot touch the product twice across its two roots

The mixed term of the quadratic is strictly negative between the
two evaluation sites. The remaining two terms use positive slopes.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Polynomial Set

def cross (c d t : ℝ) := (t-c)*(t-d)
def speed (c d t : ℝ) := t-c+(t-d)

theorem cross_deriv (c d t : ℝ) : HasDerivAt (cross c d) (speed c d t) t := by
  convert! ((hasDerivAt_id' t).sub_const c).mul ((hasDerivAt_id' t).sub_const d) using 1
  unfold speed
  ring

variable {a b c d m : ℝ} {f g : ℝ → ℝ}

theorem polar (hb : b < c) (hc : c < d) (hd : d < m)
    {r t u v : ℝ} (hrt : r < t) (hu : 0 < u) (hv : 0 < v) :
    2*(cross c d m*t-cross c d b*r) <
    (m-b)*((speed c d b*r+cross c d b*u)+(speed c d m*t+cross c d m*v)) := by
  have h := sub_pos.mpr ((hb.trans hc).trans hd)
  have A : 0 < cross c d b := mul_pos_of_neg_of_neg (sub_neg.mpr hb)
    (sub_neg.mpr (hb.trans hc))
  have B : 0 < cross c d m := mul_pos (sub_pos.mpr (hc.trans hd)) (sub_pos.mpr hd)
  have C := mul_pos (add_pos (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hd))
    (mul_pos (sub_pos.mpr (hb.trans hc)) (sub_pos.mpr (hc.trans hd)))) (sub_pos.mpr hrt)
  have D := mul_pos h (add_pos (mul_pos A hu) (mul_pos B hv))
  unfold cross speed at *
  linarith only [C,D]

def Hit (I : ℝ[X]) (c d : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  I.eval t = cross c d t * f t ∧
  I.derivative.eval t = speed c d t * f t + cross c d t * g t

theorem quadratic {I : ℝ[X]} (hi : I.natDegree ≤ 2) :
    2*(I.eval m-I.eval b) = (m-b)*(I.derivative.eval b+I.derivative.eval m) := by
  have ht := I.natDegree_derivative_le
  simp only [eval_eq_sum_range' (show I.natDegree < 3 by omega),
    eval_eq_sum_range' (show I.derivative.natDegree < 2 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  ring

theorem no_pair {I : ℝ[X]} (hab : a < b) (hb : b < c) (hc : c < d) (hd : d < m)
    (hi : I.natDegree ≤ 2) (hr : Bending a m f g)
    (h₁ : Hit I c d (rest a f g) (growth a f g) b)
    (h₂ : Hit I c d (rest a f g) (growth a f g) m) : False := by
  have hm := (hb.trans hc).trans hd
  have h := polar hb hc hd (hr.rise hab hm) (hr.pos b ⟨hab,hm.le⟩)
    (hr.pos m ⟨hab.trans hm,le_rfl⟩)
  rw [← h₁.1,← h₂.1,← h₁.2,← h₂.2] at h
  exact h.ne (quadratic hi)

end
end SPR.N9.PolarGap
