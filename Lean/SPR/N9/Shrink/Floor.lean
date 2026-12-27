import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A convex-width floor at three unmodified locations

The three right factors each pay at most one unit of relative
decrease. The left factor is never moved.
-/

namespace SPR.N9.Shrink

variable {a b c i k n : ℝ} {A M d L u v w s t : ℝ}

/-- Telescope the product before and after the early pair. -/
theorem telescope (hab : a < b) (hbc : b < c) (hci : c < i) (hik : i < k) (hkn : k < n) :
    (c-a)*((i-a)*(k-a)*(n-a)-(i-b)*(k-b)*(n-b)) ≤
      3*(b-a)*((i-a)*(k-a)*(n-a)) := by
  have hac := hab.trans hbc
  have hbi := hbc.trans hci
  have hai := hab.trans hbi
  have hbk := hbi.trans hik
  have hak := hai.trans hik
  have han := hak.trans hkn
  have hck := hci.trans hik
  have hcn := hck.trans hkn
  have h₁ : (c-a)*(k-a)*(n-a) ≤ (i-a)*(k-a)*(n-a) := by gcongr
  have h₂ : (i-b)*(c-a)*(n-a) ≤ (i-a)*(k-a)*(n-a) := by gcongr
  have h₃ : (i-b)*(k-b)*(c-a) ≤ (i-a)*(k-a)*(n-a) := by gcongr
  have hd := sub_nonneg.mpr hab.le
  linarith only [mul_le_mul_of_nonneg_left h₁ hd,mul_le_mul_of_nonneg_left h₂ hd,
    mul_le_mul_of_nonneg_left h₃ hd]

private theorem allowance (ha : 0 < A) (hd : 0 < d) (hl : 0 < L)
    (ht : 0 < t) (hst : t ≤ s) (hr : A * (s - t) ≤ 3 * d * s)
    (hu : u < (L - d) * s) (hv : L * t < v) (hm : u ≤ v) :
    d*A*t ≤ A*(v-u)+3*d*v := by
  rcases le_total A (3*L) with he|he
  · linarith only [mul_nonneg ha.le (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_left he (mul_pos hd ht).le,mul_lt_mul_of_pos_left hv hd]
  have h₁ : d*(A-3*L)*s < A*(v-u) := by
    linarith only [mul_lt_mul_of_pos_left hu ha,mul_lt_mul_of_pos_left hv ha,
      mul_le_mul_of_nonneg_left hr hl.le]
  have h₂ := mul_le_mul_of_nonneg_left hst (mul_nonneg hd.le (sub_nonneg.mpr he))
  linarith only [h₁,h₂,mul_lt_mul_of_pos_left hv hd]

/-- Here u, v, w are the unchanged readings at a, b and the later
root. The third term is priced using the same chord and monotonicity. -/
theorem floor (ha : 0 < A) (hd : 0 < d) (hl : 0 < L) (hM : 0 < M)
    (ht : 0 < t) (hst : t ≤ s) (hr : A * (s - t) ≤ 3 * d * s)
    (hu : u < (L - d) * s) (hv : L * t < v) (hm : u ≤ v) (hn : v ≤ w)
    (hc : M * (v - u) ≤ d * (w - v)) :
    A*(L+M)*t < (A+3*M)*w := by
  have he := allowance ha hd hl ht hst hr hu hv hm
  apply (mul_lt_mul_iff_right₀ hd).mp
  linarith only [mul_le_mul_of_nonneg_left hc ha.le,
    mul_le_mul_of_nonneg_left hn (mul_pos hM hd).le,
    mul_lt_mul_of_pos_left hv (mul_pos hd ha),mul_le_mul_of_nonneg_left he hM.le]

end SPR.N9.Shrink

