import SPR.N9.Cross.Tangent

/-!
# Paying for the unknown near pole and the three remote distances
-/

namespace SPR.N9.Cross

noncomputable section

namespace Tangent

variable {T k : ℝ}

theorem cap {z : ℝ} (ht : 0 < T) (hz : T * z < 1) :
    L T k z ≤ T * k ^ 2 := by
  have he : T * k ^ 2 - L T k z = T * (k - z) ^ 2 / (1 - T * z) := by
    unfold L R
    field_simp [(sub_pos.mpr hz).ne']
    ring
  have h₁ := div_nonneg (mul_nonneg ht.le (sq_nonneg (k - z))) (sub_nonneg.mpr hz.le)
  exact sub_nonneg.mp (he.symm ▸ h₁)

theorem doubled {b S : ℝ} (ht : 0 < T) (hb : 0 < b) (hh : T * (7 * b / 5) < 1)
    (hz : T * S < 1) :
    41 * b * (1 - R T (7 * b / 5)) ≤ 70 * (2 * L T (7 * b / 5) b - L T (7 * b / 5) S) := by
  have hp : 0 < 1 - T * b := by linarith only [hh]
  have he : (70 * (2 * L T (7 * b / 5) b - T * (7 * b / 5) ^ 2) - 41 * b * (1 - R T (7 * b / 5)))*
      (1 - T * b) = 7 * T ^ 2 * b ^ 3 * (207 - 287 * T * b) / 25 := by
    unfold L R
    have hc := div_mul_cancel₀ b hp.ne'
    linear_combination -140 * (1 - T * (7 * b / 5)) ^ 2 * hc
  have hc : 0 ≤ 207 - 287 * T * b := by linarith only [hh]
  have h₁ := nonneg_of_mul_nonneg_left (he.symm ▸
    (show 0 ≤ 7 * T ^ 2 * b ^ 3 * (207 - 287 * T * b) / 25 by positivity)) hp
  linarith only [cap (k := 7 * b / 5) ht hz,h₁]

theorem ascend {x z : ℝ} (ht : 0 < T) (hx : 0 ≤ x) (hz : x ≤ z) (k : ℝ) :
    (1 - R T k) * (z - x) ≤ U T k z - U T k x := by
  have ha := hx.trans hz
  have h₁ : 0 < 1 + T * z := by positivity
  have h₂ : 0 < 1 + T * x := by positivity
  have e : U T k z - U T k x =
      (z - x) * (1 - R T k / ((1 + T * z) * (1 + T * x))) := by
    unfold U
    have h₃ := div_sub_div z x h₁.ne' h₂.ne'
    rw [show z - R T k * (z / (1 + T * z)) - (x - R T k * (x / (1 + T * x))) =
      (z - x) - R T k * (z / (1 + T * z) - x / (1 + T * x)) by ring,h₃]
    ring
  rw [e,mul_comm (z - x)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hz)
  apply sub_le_sub_left
  exact div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

theorem spend {z : ℝ} (ht : 0 < T) (hk : 0 < k) (hh : T * k < 1) (hz : 0 < z) :
    2 * k * U T k z ≤ (1 - R T k) * (2 * k * z + z ^ 2) := by
  have h₀ := small ht hk hh
  have h₁ : 2 * k * R T k * T ≤ 1 - R T k := by
    unfold R
    linarith only [mul_nonneg (sq_nonneg (T * k)) (show 0 ≤ 3 - 2 * T * k by linarith only [hh])]
  have hc := mul_nonneg h₀.le (mul_pos ht hz).le
  have he := mul_le_mul_of_nonneg_right h₁ hz.le
  unfold U
  field_simp
  linarith only [he,mul_nonneg hc hz.le]

end Tangent
end
end SPR.N9.Cross

