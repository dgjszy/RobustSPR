import SPR.N9.Billing.Site

/-!
# A dimensionless reserve forced by the two-pole distance
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem distance :
    S.δ * (S.L.v - S.b) < (S.b - S.L.r) * (S.b - S.L.α) := by
  have he := S.L.ξb S.mark
  have h₁ := mul_lt_mul (sub_lt_sub_left he S.L.u)
    (sub_lt_sub_left he S.L.v).le (sub_pos.mpr (S.L.bv S.mark)) (sub_pos.mpr S.L.ξu).le
  have h₂ := mul_lt_mul (sub_lt_sub_right he S.L.r) (sub_lt_sub_right he S.L.α).le
    (sub_pos.mpr S.L.αξ) (sub_pos.mpr (S.L.rb S.mark)).le
  rw [← S.ubs]
  exact h₁.trans (S.L.distance.trans h₂)

theorem delta_bound : S.δ * S.n ^ 2 < S.V := by
  have ha : 2 < S.a := S.L.threshold S.mark
  have h₁ := sub_pos.mpr (S.L.rb S.mark)
  have h₂ := sub_pos.mpr (S.L.αξ.trans (S.L.ξb S.mark))
  have h₃ : (S.b - S.L.r) + (S.b - S.L.α) < 2 * S.B + S.a := by
    rw [B]
    linarith only [S.L.α_floor]
  have hs := pow_lt_pow_left₀ h₃ (add_pos h₁ h₂).le (by decide : (2 : ℕ) ≠ 0)
  have h₄ : 4 * S.δ * (S.L.v - S.b) < (2 * S.B + S.a) ^ 2 := by
    linarith only [hs,S.distance,sq_nonneg ((S.b - S.L.r) - (S.b - S.L.α))]
  have h₅ : S.B * (S.a + 1) < S.a + 1 :=
    mul_lt_of_lt_one_left (add_pos S.L.ap one_pos) S.B1
  have h₆ : 4 * (S.a + 1) ≤ 3 * S.a ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ 3 * S.a + 2 by linarith only [ha])]
  rw [n,V]
  have hp := S.L.ap
  have hv := S.L.va
  rw [δ,B] at h₄ ⊢
  rw [B] at h₅
  field_simp
  linarith only [h₄,h₅,h₆]

end Site

end
end SPR.N9.Billing

