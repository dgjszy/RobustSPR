import SPR.N9.FreeTail.Span

/-!
# A strict inequality with neither of the last two weak roots
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem pFee_ge : 1 ≤ C.pFee := by
  have he : C.lastCap ≤ C.p - C.v := min_le_left _ _
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (sub_nonneg.mpr he) (sub_pos.mpr C.zv).le)
    (mul_pos (sub_pos.mpr (C.zv.trans (C.vj.trans C.jp))) C.lastCap_pos).le)

theorem lFee_gt : 1 < C.lFee :=
  lt_add_of_pos_right _ (div_pos (mul_pos C.lastSpan_pos (sub_pos.mpr C.zv))
    (mul_pos (add_pos (add_pos C.lastCap_pos (sub_pos.mpr C.zv)) C.lastSpan_pos) C.lastCap_pos))

theorem span_margin :
    C.lFee * (C.coreGain * C.fifthShape * C.fifthHeight / C.earlyMass) +
      C.pFee * (C.windowFee * C.secondFee * C.lateRisk) < 1 - C.shiftLoss := by
  have h₁ := mul_lt_mul_of_pos_right C.fee_l (div_pos C.positive_front C.earlyMass_pos)
  have h₂ := mul_lt_mul_of_pos_right C.fee_p
    (mul_pos (mul_pos (one_pos.trans C.windowFee_gt)
      (one_pos.trans C.secondFee_gt)) C.lateRisk_pos)
  exact (add_lt_add h₁ h₂).trans C.marked_margin

theorem price_left :
    C.lFee * (C.coreGain * C.fifthHeight / C.earlyMass) +
      C.pFee * C.lateRisk < 1 - C.shiftLoss := by
  have h₁ := mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right C.coreGain_pos C.fifthShape_gt) C.fifthHeight_pos
  have h₂ := lt_mul_of_one_lt_left C.lateRisk_pos
    (one_lt_mul_of_lt_of_le C.windowFee_gt C.secondFee_gt.le)
  exact (add_lt_add (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right h₁ C.earlyMass_pos) (one_pos.trans C.lFee_gt))
    (mul_lt_mul_of_pos_left h₂ (one_pos.trans_le C.pFee_ge))).trans C.span_margin

theorem risk_budget : C.windowFee * C.lateRisk < 1 - C.shiftLoss := by
  have h := mul_pos (one_pos.trans C.lFee_gt)
    (div_pos C.positive_front C.earlyMass_pos)
  have h₁ := (lt_add_of_pos_left _ h).trans C.span_margin
  have h₂ := mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right (one_pos.trans C.windowFee_gt) C.secondFee_gt) C.lateRisk_pos
  have h₃ := mul_pos (one_pos.trans C.windowFee_gt) C.lateRisk_pos
  exact (h₂.trans_le (le_mul_of_one_le_left (h₃.trans h₂).le C.pFee_ge)).trans h₁


end SPR.N9.FreePin.Layout
end
