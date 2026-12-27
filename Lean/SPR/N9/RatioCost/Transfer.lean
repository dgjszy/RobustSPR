import SPR.N9.RatioCost.Debt

/-!
# Remove the fourth location from the three smooth factors
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- Only positive factors are canceled. L and R contain the secant and the root ratios. -/
theorem transfer {L R V Z B H D δ β : ℝ}
    (hl : 0 < L) (hr : 0 < R) (hv : 0 < V) (hv' : V < 1) (hz : 0 < Z) (hz' : Z < V)
    (hb : B < 1) (hh : H < 1) (hd : D < V) (hp : 0 < δ) (hβ : δ < β)
    (hf : (1 - H) * (1 - B) * V * (V - D) < (V - H) * (V - B) * (1 - D))
    (h : L * (V + β) * (V - H) * (V - B) * V < R * (V + δ) * (V - D) * (V - Z) ^ 2) :
    L * (1 + β) * (1 - H) * (1 - B) < R * (1 + δ) * (1 - D) * (1 - Z) ^ 2 := by
  have hd' := sub_pos.mpr (hd.trans hv')
  have ht := sub_pos.mpr hd
  have hp' := add_pos hv hp
  have hg := add_pos hv (hp.trans hβ)
  have h₁ : L * (V + β) * (1 - H) * (1 - B) * V ^ 2 <
      R * (V + δ) * (1 - D) * (V - Z) ^ 2 := by
    apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [mul_lt_mul_of_pos_right h hd',
      mul_lt_mul_of_pos_left hf (mul_pos (mul_pos hl hg) hv)]
  have h₂ : V - Z < V * (1 - Z) := by
    linarith only [mul_pos hz (sub_pos.mpr hv')]
  have h₃ : (1 + β) * (V + δ) < (V + β) * (1 + δ) := by
    linarith only [mul_pos (sub_pos.mpr hβ) (sub_pos.mpr hv')]
  have h₄ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h₂ (sub_pos.mpr hz').le (by decide : 2 ≠ 0))
    (mul_pos (mul_pos (mul_pos hr hp') hd') (add_pos one_pos hp))
  have h₅ := mul_lt_mul_of_pos_right h₃
    (mul_pos (mul_pos (mul_pos hl (sub_pos.mpr hh)) (sub_pos.mpr hb)) (pow_pos hv 2))
  apply lt_of_mul_lt_mul_right _ (mul_pos hp' (pow_pos hv 2)).le
  linarith only [h₄,h₅,mul_lt_mul_of_pos_right h₁ (add_pos one_pos hp)]

end
end SPR.N9.RatioCost
