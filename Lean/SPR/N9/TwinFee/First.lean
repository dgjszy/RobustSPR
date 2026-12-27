import SPR.N9.TwinFee.Shift

/-!
# Both Newton terms dominate the short-distance upper gain
-/
namespace SPR.N9.TwinFee
noncomputable section

def cost (b g e k : ℝ) := 1 / (g + b) + k / (1 + b) + 1 / (1 + b - e)

def factor (g h b k : ℝ) :=
  (1 + 2 * h) * (1 + h) * ((1 + b * (1 / g))^2 * (1 + k * b))

variable {b g h k e U : ℝ}

theorem first (hb : 0 < b) (hs : b ≤ 1 / 16) (hg : 1 ≤ g)
    (hk : 0 ≤ k) (ht : k ≤ 1) (hh : 0 < h) (hl : h < 1)
    (he : e = (1 - h)^2 / (2 * (g - h) - (g - 1))) (hu : b ≤ U) :
    factor g h b k ≤ (1 + h / b) * (1 + (1 - b^2) * U * cost b g e k) := by
  have gp : 0 < g := by linarith
  obtain ⟨ep,et,es⟩ := displacement hh hg hl he
  have ht₁ : e < 1 := by linarith
  have hv : 0 < 1 + b - e := by linarith
  have hp : 0 < cost b g e k := by unfold cost; positivity
  have hk₁ : 0 ≤ 1 - b := by linarith
  have hq := pole_shift hb hg ep.le ht₁ es
  have hv₁ : 1 + k + 1 / g + (1 - 2 * h) * (1 / g) / (2 * (1 + b)) ≤
      (1 + b) * cost b g e k := by
    unfold cost
    rw [mul_add (1 + b),mul_add (1 + b),mul_div_cancel₀ _ (by positivity : 1 + b ≠ 0)]
    linarith only [hq]
  refine (short hb hs (by positivity : 0 ≤ 1 / g) (one_div_le_one_div_of_le zero_lt_one hg |>.trans
    (by simp)) hk ht hh.le hl.le).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  linarith only [mul_le_mul_of_nonneg_left hv₁ (mul_nonneg hk₁ hb.le),
    mul_le_mul_of_nonneg_right hu (mul_nonneg (show 0 ≤ 1 - b^2 by nlinarith) hp.le)]

end
end SPR.N9.TwinFee
