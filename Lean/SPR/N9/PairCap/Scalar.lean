import SPR.N9.ThirdCost.Scalar

/-!
# A two-root bound independent of the position of the fifth contact

Write the debit in terms of V and D-V. A single weighted square
removes V without placing either late root at the other one.
-/
namespace SPR.N9.PairCap
noncomputable section
open Real
variable {v d h k u t l : ℝ}

theorem weighted (hv : 0 < v) (hd : v < d)
    (he : v * t ^ 2 + (d - v) * l ^ 2 < d * v * (d - v)) :
    t + l < d := by
  have hp := hv.trans hd
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2)
    (mul_pos hv (sub_pos.mpr hd)).le
  linarith only [mul_lt_mul_of_pos_left he hp,hm,sq_nonneg (v * t - (d - v) * l)]

/-- The two late roots can occur in either order. -/
theorem coupled (hv : 0 < v) (hd : v < d) (hh : d < h) (hk : d < k)
    (hu : u ≤ 1) (he : (h - v) / h * ((k - v) / k) < u * ((d - v) / d)) :
    √((h - d) * (k - d)) + √((1 - u) * (h * k)) < d := by
  have hp := hv.trans hd
  have h₁ := hp.trans hh
  have h₂ := hp.trans hk
  apply weighted hv hd
  rw [sq_sqrt (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hk)).le,
    sq_sqrt (mul_nonneg (sub_nonneg.mpr hu) (mul_pos h₁ h₂).le)]
  field_simp at he
  linarith only [he]

theorem smaller (hv : 0 < v) (hd : v < d) (hk : d < k) (hh : k ≤ h)
    (hu : u ≤ 1) (he : (h - v) / h * ((k - v) / k) < u * ((d - v) / d)) :
    (1 + √(1 - u)) * k < 2 * d := by
  have hk' := hv.trans (hd.trans hk)
  have hf := coupled hv hd (hk.trans_le hh) hk hu he
  have ht := sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (sub_le_sub_right hh d) (sub_pos.mpr hk).le)
  have hl := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hk'.le)
    (sub_nonneg.mpr hu))
  rw [← sq,sqrt_sq (sub_pos.mpr hk).le] at ht
  rw [← sq,sqrt_mul (sub_nonneg.mpr hu),sqrt_sq hk'.le] at hl
  linarith only [hf,ht,hl]

end
end SPR.N9.PairCap
