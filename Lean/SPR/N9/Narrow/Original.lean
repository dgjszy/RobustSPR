import SPR.N9.Narrow.Rebuild

/-!
# Negativity survives the split with the same low share
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


theorem restored_eq :
    S.m * (1 - (1 + S.B * S.lowPrice.rate) * S.lowPrice.mul) +
      (1 - S.m) * (1 - (1 + S.B * S.highPrice.rate) * S.highPrice.mul) = S.restored := by
  have ha : S.adjusted * S.total S.B = S.low * S.hatP - S.high S.B * S.hatY :=
    div_mul_cancel₀ _ (S.total_pos S.Bp.le S.B1).ne'
  have ht : S.total S.B = S.low + S.high S.B := rfl
  obtain ⟨hl,hh⟩ := S.original_mul
  obtain ⟨hp,hq⟩ := S.original_rate
  rw [restored,hp,hq,ht]
  rw [ht] at ha
  linear_combination -(1 + S.B * (S.eRate S.b + S.hatP)) * hl -
    (1 + S.B * (S.eRate S.b - S.hatY)) * hh + S.B * S.Y * ha

theorem original_neg :
    S.m * S.assess S.lowPrice + (1 - S.m) * S.assess S.highPrice < 0 := by
  apply lt_of_eq_of_lt _ S.combined
  rw [assess,assess,← S.restored_eq]
  linear_combination (norm := ring) S.original_fee

end Site

end
end SPR.N9.Billing

