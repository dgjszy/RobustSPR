import SPR.N9.Short66.Allowance

/-!
# Two endpoint prices suffice at the actual weight
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (S : Source G)

theorem cost_mono {a c : ℝ} (ha : G.a ≤ a) (hc : S.c ≤ c) :
    variableCost G.ℓ (budget S) (charge G) G.V G.a S.c G.σ ≤
    variableCost G.ℓ (budget S) (charge G) G.V a c G.σ := by
  have hv := G.vp
  have hp := charge_nn (G := G)
  have h₀ := G.ap
  have h₁ := G.lp
  have h₂ := cp S
  unfold variableCost
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr G.s1.le)
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha hp) (free_pos S).le) _
    · apply mul_le_mul _ (add_le_add_right (mul_le_mul_of_nonneg_left hc hv.le) 1)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h₀.le ha 2) hp) h₁.le
  · apply mul_le_mul_of_nonneg_left _ G.sp.le
    unfold tail
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_right ha hv.le) 1) (sq_nonneg _)

theorem interpolate {l n p v a c w K : ℝ} (hw : 0 < w) (hb : w < v*c)
    (h₀ : variableCost l n p v a c 0 ≤ K)
    (h₁ : variableCost l n p v a c (v*c) ≤ K) :
    variableCost l n p v a c w ≤ K := by
  apply le_of_mul_le_mul_left _ (hw.trans hb)
  unfold variableCost at *
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hb.le),
    mul_le_mul_of_nonneg_left h₁ hw.le]

end
end SPR.N9.Short66
