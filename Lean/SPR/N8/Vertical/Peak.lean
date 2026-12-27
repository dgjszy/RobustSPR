import Mathlib.Tactic

/-!
# An adaptive point in the first window

The same bound applies on either side of a = d. Only d ≥ 2/3 is needed.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

private theorem small {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (ht : l ≤ 1)
    (he : a * l ≤ 2 * l - 1) : (1 - a * l) ^ 2 ≤ 1 - a := by
  linarith only [mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (mul_nonneg ha hl.le) ht).trans he) ha]

private theorem large {a d l : ℝ} (hd : 2 / 3 ≤ d) (ha : d ≤ a) (ht : a < 1)
    (he : (2 - a) * l = 1) (hl : 0 < l) (hx : l < 1) :
    (2 - d) * l * (1 - d * l) ^ 2 ≤ 1 - d := by
  let r := 1/(2-d)
  have hp : 0 < d := by linarith only [hd]
  have hv : 0 < 2-d := by linarith only [ha,ht]
  have hr : 0 < r := by unfold r; positivity
  have hu : (2-d)*r = 1 := mul_div_cancel₀ _ hv.ne'
  have hb : r ≤ l := (div_le_iff₀ hv).mpr (by
    linarith only [he,mul_le_mul_of_nonneg_right ha hl.le])
  have h₁ : 1 ≤ d*(l+r) := by
    have h₂ : 1/2 ≤ d*r := by
      linarith only [hu,mul_le_mul_of_nonneg_right hd hr.le]
    linarith only [h₂,mul_le_mul_of_nonneg_left hb hp.le]
  have hj : l*(1-d*l) ≤ r*(1-d*r) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₁)]
  have hk : 0 ≤ 1-d*l := sub_nonneg.mpr
    ((mul_le_of_le_one_right hp.le hx.le).trans (ha.trans ht.le))
  have hn := mul_le_mul hj (sub_le_sub_left (mul_le_mul_of_nonneg_left hb hp.le) 1)
    hk (by have : 0 ≤ 1-d*r := by linarith only [hk,mul_le_mul_of_nonneg_left hb hp.le]
           positivity)
  calc
    _ ≤ (2-d)*r*(1-d*r)^2 := by linarith only [mul_le_mul_of_nonneg_left hn hv.le]
    _ ≤ _ := by
      rw [hu,one_mul]
      exact small hp.le hr (hb.trans hx.le) (by linarith only [hu])

theorem peak {a d η : ℝ} (ha : 0 < a) (hat : a < 1) (hd : 2 / 3 ≤ d)
    (he : d ≤ η) (het : η < 1) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ 1 ≤ (2 - d) * l ∧
      (2 - d) * ((1 - a * l) * (1 - η * l)) ^ 2 ≤ 4 * (1 - d) * (1 - l) * (1 - a) := by
  let m := max a d
  have hm : m < 1 := max_lt hat (he.trans_lt het)
  have hv : 1 < 2-m := by linarith only [hm]
  have ht := zero_lt_one.trans hv
  let l := 1/(2-m)
  have hl : 0 < l := one_div_pos.mpr ht
  have hu : l < 1 := (div_lt_one ht).mpr hv
  have hx : (2-m)*l = 1 := mul_div_cancel₀ _ ht.ne'
  have h₁ : 1 ≤ (2-d)*l := by
    linarith only [hx,mul_le_mul_of_nonneg_right (show d ≤ m from le_max_right _ _) hl.le]
  refine ⟨l,hl,hu,h₁,?_⟩
  have h₂ : 0 < 2-d := by linarith only [he,het]
  have h₃ : 0 < 1-η*l := by
    linarith only [hu,mul_lt_of_lt_one_left hl het]
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h₃.le (sub_le_sub_left (mul_le_mul_of_nonneg_right he hl.le) 1) 2)
    (sq_nonneg _)) h₂.le)
  rcases le_total a d with h|h
  · rw [show m = d from max_eq_right h] at hx
    have hb := small ha.le hl hu.le (by linarith only [hx,mul_le_mul_of_nonneg_right h hl.le])
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) h₂.le).trans ?_
    rw [show 1-d*l = 2*(1-l) by linarith only [hx]]
    apply le_of_eq
    linear_combination -4*(1-a)*(1-l)*(hx)
  · rw [show m = a from max_eq_left h] at hx
    have hb := large hd h hat hx hl hu
    rw [show 1-a*l = 2*(1-l) by linarith only [hx]]
    have hq : 1-l = (1-a)*l := by linarith only [hx]
    conv_lhs => rw [mul_pow,sq (1-l),hq]
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_left hb
      (mul_nonneg (sq_nonneg (1-a)) hl.le)]

end
end SPR.N8.Vertical
