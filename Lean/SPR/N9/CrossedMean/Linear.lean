import SPR.N9.CrossedPrice.Combine
import SPR.N9.FourValues.Monic

/-!
# Using the ordinary width before translation

The affine minorant is tested only at powers actually present.
A fixed zero coefficient never requires a strict inequality.
-/
namespace SPR.N9.CrossedMean
noncomputable section
open Polynomial SPR.N8

def term (A h t : ℝ) (i : ℕ) := t ^ i * (A + (i : ℝ) * h / t)

def action (W : ℝ[X]) (A h t : ℝ) := A * W.eval t + h * W.derivative.eval t

variable {W : ℝ[X]} {t : ℝ}

theorem decompose (hd : W.natDegree ≤ 4) (ht : 0 < t) (A h : ℝ) :
    action W A h t = ∑ i ∈ Finset.range 5, W.coeff i * term A h t i := by
  have he := W.natDegree_derivative_le
  rw [action, eval_eq_sum_range' (show W.natDegree < 5 by omega),
    eval_eq_sum_range' (show W.derivative.natDegree < 4 by omega)]
  norm_num [term, Finset.sum_range_succ, coeff_derivative]
  field_simp
  ring

def unitCost (I J A B z x : ℝ) (i : ℕ) :=
  J * term A (-(x - z)) x i - I * term B (x - z) z i

theorem combine (hw : Middle.Width W) {z x v : ℝ}
    (hz : 0 < z) (hx : 0 < x) (hv : 0 < v) {I J A B a b : ℝ}
    (h : ∀ i, i ≤ 4 → 0 < W.coeff i →
      v ^ i * (a + i * b) ≤ unitCost I J A B z x i) :
    action W a (b * v) v ≤
      J * action W A (-(x - z)) x - I * action W B (x - z) z := by
  rw [decompose hw.degree hv, decompose hw.degree hx, decompose hw.degree hz,
    Finset.mul_sum, Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hc := hw.coeff i
  rcases hc.eq_or_lt with he|hp
  · simp [← he]
  have hu := h i (by rw [Finset.mem_range] at hi; omega) hp
  have he : term a (b * v) v i = v ^ i * (a + i * b) := by
    rw [term,← mul_assoc, mul_div_cancel_right₀ _ hv.ne']
  rw [he]
  unfold unitCost at hu
  linarith only [mul_le_mul_of_nonneg_left hu hp.le]

end
end SPR.N9.CrossedMean
