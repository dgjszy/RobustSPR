import SPR.N9.Earlier.Chord
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The value at the earlier location versus the tangent at the later one
-/
namespace SPR.N9.Earlier
noncomputable section
open Polynomial
variable {W : ℝ[X]} {u v d : ℝ}

theorem tangent (hw : ∀ i, 0 ≤ W.coeff i) (hd : W.natDegree ≤ 4)
    (hu : 0 < u) (hv : u < v) (hl : v < d) (hr : 0 ≤ W.derivative.eval v)
    (h : (d - u) * loss u v ≤ 4 * v ^ 3) :
    (d - u) * W.eval u ≤ (d - v) * W.eval v +
      (u - v) * ((d - v) * W.derivative.eval v - W.eval v) := by
  have hp := sub_pos.mpr (hv.trans hl)
  have a := mul_le_mul_of_nonneg_left (chord hw hd hu hv) hp.le
  have b := mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg (v-u)) hr)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos (hu.trans hv) 3))
  linarith only [a,b]

/-- The denominator here is positive at both trial locations. -/
def fee (S : ℝ[X]) (c j t : ℝ) := S.eval t / ((t-c)*(j-t))

theorem rising {c j : ℝ} {S : ℝ[X]} (hu : 0 < u) (hv : u < v)
    (hl : v < d) (hw : ∀ i, 0 ≤ W.coeff i) (hd : W.natDegree ≤ 4)
    (hr : 0 ≤ W.derivative.eval v) {k : ℝ} (hk : 0 < k)
    (a : fee S c j u = k * ((d - u) * W.eval u))
    (b : fee S c j v = k * ((d - v) * W.eval v))
    (g : HasDerivAt (fee S c j) (k * ((d - v) * W.derivative.eval v - W.eval v)) v)
    (h : (d - u) * loss u v ≤ 4 * v ^ 3) :
    fee S c j u ≤ fee S c j v + (u - v) * deriv (fee S c j) v := by
  rw [g.deriv,a,b]
  linarith only [mul_le_mul_of_nonneg_left (tangent hw hd hu hv hl hr h) hk.le]

end
end SPR.N9.Earlier
