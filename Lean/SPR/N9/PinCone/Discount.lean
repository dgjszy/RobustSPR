import SPR.N9.TerminalGap.Radius

/-!
# Paying both denominators using a single distance

An upper bound on the product of the two terminal distances controls
the product of their relative changes at any earlier test point.
-/
namespace SPR.N9.PinCone
noncomputable section
variable {p q j t Y w v : ℝ}

theorem discount (ht : t < j) (hp : j < p) (hq : j < q)
    (hy : 0 < Y) (hc : (p - j) * (q - j) ≤ Y ^ 2) :
    ((p - j) * (q - j)) ^ 2 / ((p - t) * (q - t)) ^ 2 ≤
      (Y / (Y + (j - t))) ^ 4 := by
  have d := sub_pos.mpr ht
  have e : ((j-t)/Y)^2 * ((p-j)*(q-j)) ≤ (j-t)^2 := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hy)]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  have h := TerminalGap.compare_charge hp hq ht (div_pos d hy) e
  have h₁ := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)
  have h₂ := mul_pos (sub_pos.mpr (ht.trans hp)) (sub_pos.mpr (ht.trans hq))
  have g : (p-j)*(q-j)/((p-t)*(q-t)) ≤ (Y/(Y+(j-t)))^2 := by
    unfold TerminalGap.charge at h
    rw [show 1+(j-t)/Y = (Y+(j-t))/Y by rw [add_div,div_self hy.ne']] at h
    rw [div_pow,mul_one_div,div_div] at h
    rw [div_pow,div_le_div_iff₀ h₂ (sq_pos_of_pos (add_pos hy d))]
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hy) h₂) h₁] at h
    linarith only [h]
  rw [← div_pow,show 4 = 2 * 2 by decide,pow_mul]
  exact pow_le_pow_left₀ (div_nonneg h₁.le h₂.le) g _

theorem triple_discount (hw : w < v) (hv : v < t) (ht : t < j) :
    (j - w) ^ 2 * (j - v) / ((t - w) ^ 2 * (t - v)) ≤ ((j - v) / (t - v)) ^ 3 := by
  have e : (j-w)/(t-w) ≤ (j-v)/(t-v) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hw.trans hv)) (sub_pos.mpr hv)]
    linarith only [mul_pos (sub_pos.mpr hw) (sub_pos.mpr ht)]
  have g := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (hw.trans (hv.trans ht)).le)
    (sub_nonneg.mpr (hw.trans hv).le)) e 2
  rw [show 3 = 2 + 1 by decide,pow_succ _ 2,← div_mul_div_comm,← div_pow]
  exact mul_le_mul_of_nonneg_right g
    (div_nonneg (sub_nonneg.mpr (hv.trans ht).le) (sub_nonneg.mpr hv.le))

end
end SPR.N9.PinCone
