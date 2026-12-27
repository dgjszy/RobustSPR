import SPR.N9.Anchor.Lower

/-!
# Pairing the logarithmic prices without endpoint maximization
-/

namespace SPR.N9.Anchor

noncomputable section

/-- Increasing a denominator at a cost of one difference of reciprocal distances. -/
private theorem peel {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 1 / b ≤ C) :
    (C + (1 / a - 1 / b)) * a ≤ C * b := by
  have hb := ha.trans_le hab
  have he : 1 / a * a = (1 / b) * b := by field_simp
  linear_combination (b - a) * hc + he

private theorem twice {a b c C : ℝ} (ha : 0 < a) (hb : a ≤ b) (hc : a ≤ c)
    (hB : 1 / b ≤ C) (hC : 1 / c ≤ C) :
    (C + (1 / a - 1 / b) + (1 / a - 1 / c)) * a ^ 2 ≤ C * (b * c) := by
  have he := sub_nonneg.mpr (one_div_le_one_div_of_le ha hb)
  rw [sq,← mul_assoc,← mul_assoc C]
  exact le_trans (mul_le_mul_of_nonneg_right (peel ha hc (hC.trans
    (le_add_of_nonneg_right he))) ha.le) (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (peel ha hb hB) (ha.le.trans hc))

private theorem full {a C : ℝ} (ha : 0 < a) (hb : a ≤ 1) (hC : 1 ≤ C) :
    (C + 2 * (1 / a - 1)) * a ^ 2 ≤ C := by
  have hh : 1 / (1:ℝ) ≤ C := by simpa
  have he := twice ha hb hb hh hh
  simp only [div_one,mul_one] at he
  linear_combination he

/-- The three tail factors cancel the full excess in the slope. -/
theorem envelope {u v h l p q K : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hvh : v ≤ h) (hvl : v ≤ l) (hu' : u ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) (hk : 1 / u ≤ K) :
    (K + (1 / v - 1 / h) + (1 / v - 1 / l) + 2 * (1 / p - 1) + 2 * (1 / q - 1)) *
      (v * p * q) ^ 2 ≤ K * (h * l) := by
  have hv := hu.trans_le huv
  have hB := (one_div_le_one_div_of_le (hu.trans_le huv) hvh).trans
    ((one_div_le_one_div_of_le hu huv).trans hk)
  have hC := (one_div_le_one_div_of_le (hu.trans_le huv) hvl).trans
    ((one_div_le_one_div_of_le hu huv).trans hk)
  have hc : 1 ≤ K + (1 / v - 1 / h) + (1 / v - 1 / l) := by
    have he : 1 ≤ 1 / u := by simpa using one_div_le_one_div_of_le hu hu'
    linarith only [he,hk,one_div_le_one_div_of_le hv hvh,one_div_le_one_div_of_le hv hvl]
  have hd : 1 ≤ 1 / p := by simpa using one_div_le_one_div_of_le hp hp'
  have ht := full hq hq' (hc.trans (le_add_of_nonneg_right (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hd))))
  have he := (mul_le_mul_of_nonneg_right ht (sq_nonneg p)).trans (full hp hp' hc)
  have hf := (mul_le_mul_of_nonneg_right he (sq_nonneg v)).trans (twice hv hvh hvl hB hC)
  convert hf using 1
  ring

end
end SPR.N9.Anchor

