import SPR.N8.Bridge112.Factor

/-!
# The cubic width forces a bound on the first true and weak roots
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

namespace Positions

variable (P : Positions)

def low (x : ℝ) := (x-P.α)*(P.i-x)*(P.k-x)*(P.n-x)

def price := (P.b-P.τ)/(P.a-P.τ)*((P.d-P.b)/(P.d-P.a))*((P.z-P.b)/(P.z-P.a))

private theorem late {x y : ℝ} (h : P.b < x) (k : x ≤ y) :
    x - P.b ≤ (x - P.a) * ((y - P.b) / (y - P.a)) := by
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr ((P.ab.trans h).trans_le k))]
  linarith only [mul_nonneg (sub_nonneg.mpr P.ab.le) (sub_nonneg.mpr k)]

theorem first_ratio (h : P.low P.a < P.low P.b) : 1 < P.price := by
  have hα := P.first.trans (P.head.trans P.ra)
  have hτ := P.head.trans P.ra
  have hk := P.bx.trans P.xk
  have h₁ : P.b-P.α ≤ (P.a-P.α)*((P.b-P.τ)/(P.a-P.τ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hτ)]
    linarith only [mul_pos (sub_pos.mpr P.ab) (sub_pos.mpr P.first)]
  have h₂ := P.late P.bi P.id
  have h₃ := P.late hk P.kz.le
  have h₄ := (sub_lt_sub_left P.ab P.n).le
  have y₁ := sub_pos.mpr (hα.trans P.ab)
  have y₂ := sub_pos.mpr P.bi
  have y₃ := sub_pos.mpr hk
  have y₄ := sub_pos.mpr P.bn
  have h₅ := mul_le_mul h₁ h₂ y₂.le (y₁.le.trans h₁)
  have h₆ := mul_le_mul h₅ h₃ y₃.le ((mul_pos y₁ y₂).le.trans h₅)
  have hh := mul_le_mul h₆ h₄ y₄.le ((mul_pos (mul_pos y₁ y₂) y₃).le.trans h₆)
  have hp : 0 < P.low P.a := mul_pos (mul_pos (mul_pos (sub_pos.mpr hα)
    (sub_pos.mpr (P.ab.trans P.bi))) (sub_pos.mpr (P.ab.trans hk)))
    (sub_pos.mpr (P.ab.trans P.bn))
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [mul_one]
  exact (h.trans_le hh).trans_eq (by unfold low price; ring)

end Positions

end
end SPR.N8.Bridge112
