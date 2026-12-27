import SPR.N9.TwinFee.Bills

/-!
# Pay the Newton share and the odd decline at the same weight
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {i z k V G F E₁ E₂ Z T τ p : ℝ}

theorem reduce {a b r : ℝ} (hz : 0 ≤ z) (hx : z ≤ 1)
    (ha : a ≤ E₁) (hb : b ≤ E₂ + r) :
    (1 - z) * a + z * b - z * r ≤ (1 - z) * E₁ + z * E₂ := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left hb hz]

theorem mix (hi : 0 ≤ i) (hz : 0 ≤ z) (hx : z ≤ 1) (hc : z * k ≤ i)
    (hv : 0 < V) (hg : 1 + i / V ≤ G) (hf : G ≤ F)
    (h₁ : Z + 1 * (1 - Z - τ * T) ≤ E₁)
    (h₂ : Z + (1 + max i k / V) * (1 - Z - τ * T) ≤ E₂ + p)
    (h₃ : Z + F * (1 - Z - τ * T) ≤ E₁)
    (h₄ : Z + F * (1 - Z - τ * T) ≤ E₂ + p) :
    Z + G * (1 - Z - τ * T) - z * p ≤ (1 - z) * E₁ + z * E₂ := by
  rcases le_total 0 (1 - Z - τ * T) with hp | hp
  · refine le_trans ?_ (reduce hz hx h₃ h₄)
    linarith only [mul_le_mul_of_nonneg_right hf hp]
  have hk : z * max i k ≤ i := by
    rw [mul_max_of_nonneg _ _ hz]
    exact max_le (mul_le_of_le_one_left hi hx) hc
  have h : 1 + z * (max i k / V) ≤ G := by
    rw [← mul_div_assoc]
    exact le_trans (add_le_add_right (div_le_div_of_nonneg_right hk hv.le) _) hg
  refine le_trans ?_ (reduce hz hx h₁ h₂)
  linarith only [mul_le_mul_of_nonpos_right h hp]

end
end SPR.N9.TwinFee
