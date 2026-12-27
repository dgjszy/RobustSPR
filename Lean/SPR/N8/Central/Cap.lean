import SPR.N8.Central.Bias

/-!
# An upper bound on every earlier secant

Transport a possible positive right-hand contribution to the late chord.
It forces a large residue there. The extra late comparison in this case
comes from the spacing of the two physical tangencies.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

variable {p : ℝ[X]} {r N n a b x y : ℝ}

/-- Descent isolates the pole at the base point. -/
theorem large (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (hr : r < x) (hxy : x < y) (hy : y < N) (hn : N < n)
    (hb : 0 < bias p r N n x y) (h : G p r N n y < G p r N n x) :
    (x - r) * (y - r) * (y - r) < U p r n := by
  have he := sub_neg.mpr h
  rw [sec_G hd hp hr hxy hy hn] at he
  have hm := neg_of_mul_neg_right he (sub_nonneg.mpr hxy.le)
  have h₁ := mul_pos (sub_pos.mpr hr) (sub_pos.mpr (hr.trans hxy))
  have h₂ : 1 < P₀ p r N n / ((x-r)*(y-r)) := by linarith only [hb,hm]
  rw [one_lt_div h₁,P₀,lt_div_iff₀ (sub_pos.mpr (hr.trans (hxy.trans hy)))] at h₂
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hy r) h₁).trans h₂

private theorem rule (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4) (hj : 0 ≤ J p n)
    (ha : 0 < a) (hab : a < b) (hx : b < x) (hxy : x < y) (hy : y < N) (hn : N < n)
    (he : G p 0 N n a < G p 0 N n b) (hl : G p 0 N n y < G p 0 N n x) :
    bias p 0 N n x y ≤ 0 := by
  by_contra! h
  have h₁ := ha.trans hab
  have h₂ := h₁.trans hx
  have h₃ := h₂.trans hxy
  have h₄ := sub_neg.mpr hl
  have h₅ := sub_pos.mpr he
  rw [sec_G hd hp h₂ hxy hy hn,sub_zero,sub_zero] at h₄
  rw [sec_G hd hp ha hab (hx.trans (hxy.trans hy)) hn,sub_zero,sub_zero] at h₅
  have h₆ := neg_of_mul_neg_right h₄ (sub_nonneg.mpr hxy.le)
  have h₇ := pos_of_mul_pos_right h₅ (sub_nonneg.mpr hab.le)
  have ht : 1 < P₀ p 0 N n/(x*y) := by linarith only [h₆,h]
  have hp₀ := (mul_pos h₂ h₃).trans ((one_lt_div (mul_pos h₂ h₃)).mp ht)
  have hm := div_le_div_of_nonneg_left hp₀.le (mul_pos ha h₁)
    (mul_le_mul (hab.trans hx).le (hx.trans hxy).le h₁.le h₂.le)
  have hs : 0 < bias p 0 N n a b := by linarith only [hm,h₇,ht]
  have hh := bias_le hj le_rfl (hab.trans hx).le (hx.trans hxy).le
    (h₃.trans hy) (hxy.trans hy) hy hn hs
  linarith only [h₆,h₇,hm,hh]

/-- Earlier secants satisfy the same upper bound as for a monic quadratic divided by t. -/
theorem cap (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4) (hj : 0 ≤ J p n)
    (hr : 0 < r) (ha : r < a) (hab : a < b) (hx : b < x)
    (hxy : x < y) (hy : y < N) (hn : N < n)
    (he : G p 0 N n a < G p 0 N n b) (hl : G p r N n y < G p r N n x)
    (step : (x - r) * (y - r) * (y - r) < U p r n → G p 0 N n y < G p 0 N n x)
    {i j : ℝ} (hi : 0 < i) (hij : i < j) (hjx : j ≤ x) :
    G p 0 N n j - G p 0 N n i ≤ (j - i) * (1 - P₀ p 0 N n / (i * j)) := by
  have h₁ := ha.trans (hab.trans hx)
  have h₂ := hxy.trans hy
  have h₃ := h₁.trans h₂
  have h₄ : bias p 0 N n x y ≤ 0 := by
    by_contra! hh
    have hz := hh.trans_le (bias_le hj hr.le le_rfl le_rfl h₃ h₂ hy hn hh)
    exact (rule hd hp hj (hr.trans ha) hab hx hxy hy hn he
      (step (large hd hp h₁ hxy hy hn hz hl))).not_gt hh
  have h₅ : bias p 0 N n i j ≤ 0 := by
    by_contra! hh
    exact h₄.not_gt (hh.trans_le (bias_le hj le_rfl (hij.le.trans hjx)
      (hjx.trans hxy.le) (hr.trans h₃) h₂ hy hn hh))
  rw [sec_G hd hp hi hij (hjx.trans_lt h₂) hn,sub_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right h₅) (sub_nonneg.mpr hij.le)

end
end SPR.N8.Central
