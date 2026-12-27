import SPR.N8.Five.Gain
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The two-point comparison for a linear fractional function
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

def frac (a b t : ℝ) := (t-b)/(t-a)

variable {m p x a b k : ℝ}

theorem fracDerivative {t : ℝ} (ha : a < t) (b : ℝ) :
    HasDerivAt (frac a b) ((b - a) / (t - a) ^ 2) t := by
  have hd (c : ℝ) : HasDerivAt (fun z => z-c) 1 t :=
    (hasDerivAt_sub_const_iff c).mpr (hasDerivAt_id' t)
  convert! (hd b).fun_div (hd a) (sub_pos.mpr ha).ne' using 1
  ring

theorem fracFront (hm : m < p) (ha : a < b) (hb : b < m) :
    (m - b) / (p - b) < (m - a) / (p - a) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hb.trans hm)) (sub_pos.mpr (ha.trans (hb.trans hm)))]
  linarith only [mul_pos (sub_pos.mpr hm) (sub_pos.mpr ha)]

theorem fraction (hx : x < m) (hm : m < p) (hk : 0 < k) (ha : a ≤ b) (hb : b ≤ x) :
    Gain m p ((m - x) / (p - x)) k (frac a b) := by
  have h₁ := hb.trans_lt hx
  have h₂ := ha.trans_lt h₁
  have h₃ := h₂.trans hm
  have hn := sub_nonneg.mpr ha
  have hs : (m-x)/(p-x) ≤ (m-a)/(p-a) := by
    rcases (ha.trans hb).eq_or_lt with he|he
    · rw [he]
    exact (fracFront hm he hx).le
  have he : frac a b m ≤ frac a b p := by
    rw [frac,frac,div_le_div_iff₀ (sub_pos.mpr h₂) (sub_pos.mpr h₃)]
    linarith only [mul_nonneg (sub_pos.mpr hm).le hn]
  refine ⟨div_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂),he,_,_,fracDerivative h₂ b,
    fracDerivative h₃ b,by positivity,?_⟩
  have ht := pow_le_pow_left₀ (div_pos (sub_pos.mpr hx) (sub_pos.mpr (hx.trans hm))).le hs 2
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg zero_le_two (sub_nonneg.mpr he)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply le_trans (mul_le_mul_of_nonneg_right ht (div_nonneg hn (sq_nonneg _)))
  rw [div_pow]
  have := sub_pos.mpr h₂
  have := sub_pos.mpr h₃
  exact le_of_eq (by field_simp)

end
end SPR.N8.Five
