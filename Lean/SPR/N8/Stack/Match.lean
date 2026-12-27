import SPR.N8.Stack.Screen

/-!
# Matching four numerator factors with four denominator factors

A failed strict comparison persists when one cancels a denominator
factor. Interpolation then allows every intermediate numerator rate.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

namespace Secant

def wins (t p d : ℝ) := (1+(1-p)*t)*d < 1+t

variable {t p d e r s : ℝ}

theorem total (ht : 0 < t) (hp : 0 ≤ p) (hd : 1 + p * t ≤ d) (h : wins t p d) : 1 < p := by
  by_contra! hv
  have hn := mul_nonneg (sub_nonneg.mpr hv) ht.le
  unfold wins at h
  linarith only [h,mul_le_mul_of_nonneg_left hd (add_nonneg zero_le_one hn),
    mul_nonneg hn (mul_nonneg hp ht.le)]

theorem raise (ht : 0 < t) (hp : 0 ≤ p) (hd : 1 + p * t ≤ d) (hr : 0 ≤ r) (hs : r ≤ s)
    (h : wins t (p + r) (d * (1 + r * t))) : wins t (p + s) (d * (1 + s * t)) := by
  have hi := mul_nonneg hp ht.le
  have hv : 0 ≤ d := by linarith only [hd,hi]
  have hf := mul_nonneg hr ht.le
  have hu : 1+(p+r)*t ≤ d*(1+r*t) := by
    linarith only [mul_le_mul_of_nonneg_right hd (add_nonneg zero_le_one hf),mul_nonneg hi hf]
  have hm := total ht (add_nonneg hp hr) hu h
  unfold wins at *
  linarith only [h,mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hs))
    (mul_nonneg (sq_nonneg t) (show 0 ≤ p+r+s-1 by linarith only [hm,hr,hs]))]

def safe (t e p d : ℝ) (n : ℕ) :=
  ¬wins t p d → ∀ j : ℕ, j ≤ n →
    (1 + t) * (1 + e * t) ^ j ≤ (1 + (1 + j * e - p) * t) * d

theorem base (t e p d : ℝ) : safe t e p d 0 := by
  intro h j hj
  have hu := le_of_not_gt h
  simp only [Nat.eq_zero_of_le_zero hj,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one]
  exact hu

theorem push {n : ℕ} (ht : 0 < t) (hp : 0 ≤ p) (hd : 1 + p * t ≤ d) (he : 0 < e)
    (hr : e ≤ r) (h : safe t e p d n) :
    safe t e (p + r) (d * (1 + r * t)) (n + 1) := by
  intro hf j hj
  have ha : ¬wins t p d := by
    intro hv
    apply hf
    apply raise ht hp hd (r := 0) le_rfl (he.le.trans hr)
    simpa using hv
  induction j with
  | zero => exact base t e (p+r) (d*(1+r*t)) hf _ le_rfl
  | succ j ih =>
    have hh := ih (by omega)
    have hi := h ha j (by omega)
    rw [pow_succ,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (he.trans_le hr)
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left hi (mul_nonneg he.le (show 0 ≤ 1+r*t from
        (add_nonneg zero_le_one (mul_nonneg (he.le.trans hr) ht.le))))]

theorem more (ht : 0 < t) (hp : 0 ≤ p) (hd : 1 + p * t ≤ d) (hr : 0 ≤ r) :
    1 + (p + r) * t ≤ d * (1 + r * t) := by
  have hf := mul_nonneg hr ht.le
  linarith only [mul_le_mul_of_nonneg_right hd (add_nonneg zero_le_one hf),
    mul_nonneg (mul_nonneg hp ht.le) hf]

end Secant

end
end SPR.N8.Stack
