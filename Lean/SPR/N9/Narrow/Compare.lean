import SPR.N9.Narrow.Floor

/-!
# The averaged corner price is a lower bound, including zero gaps
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


theorem mass_le (s k j g : ℕ) (P : Triple) (X : ℝ) (he : g + 2 = k + j)
    (hx : S.inRange X) (hm : S.z ^ j * S.slack j X ≤ S.z * P.mul) :
    S.mass s j g X ≤ (S.layer s k * P).mul := by
  have ha : S.z ^ (g + 2) * S.slack j X ≤ S.z ^ k * (S.z * P.mul) := by
    rw [he,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (pow_pos S.zp _).le
  have hb := mul_le_mul S.front_floor ha
    (mul_pos (pow_pos S.zp _) (S.slack_pos j hx)).le S.front_pos.le
  apply le_of_mul_le_mul_left _ S.zp
  simp only [mass,Triple.mul_prod,layer]
  calc
    _ = S.δ ^ 2 / S.pad * (S.z ^ (g + 2) * S.slack j X) / S.u₀ s := by
      rw [pow_succ S.z (g + 1)]
      ring
    _ ≤ S.front * (S.z ^ k * (S.z * P.mul)) / S.u₀ s := div_le_div_of_nonneg_right hb (S.u₀p s).le
    _ = _ := by ring

theorem corner (s k j g : ℕ) (P : Triple) (hb : S.bundle j P) (hj : 0 < j)
    (he : g + 2 = k + j) (h : ∀ X, S.inRange X → 0 ≤ S.assess (S.floorPrice s k j g X)) :
    0 ≤ S.assess (S.layer s k * P) := by
  obtain ⟨X,hx,hc,hm,hr⟩ := S.average hb hj
  refine (h X hx).trans ?_
  rw [assess,assess]
  apply sub_le_sub (S.cash_le s k j P X hc)
  apply mul_le_mul_of_nonneg_left _ S.tax_pos.le
  apply div_le_div_of_nonneg_right _ S.Bp.le
  apply sub_le_sub_left
  have hp := add_pos one_pos (mul_pos S.Bp (S.slope_pos s k j hx))
  have hl := add_le_add_right (mul_le_mul_of_nonneg_left (S.slope_le s k j P X hr) S.Bp.le) 1
  exact mul_le_mul hl (S.mass_le s k j g P X he hx hm) (S.mass_pos s j g hx).le
    (hp.le.trans hl)

end Site

end
end SPR.N9.Billing

