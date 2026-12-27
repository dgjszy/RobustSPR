import SPR.N9.EarlyCharge.Outer

/-!
# Combining the fixed chord and the fifth reading

The price of the positive part is bounded after multiplication by
the true second even root. The inverse gain is the same in both inputs.
-/

noncomputable section
namespace SPR.N9.ThirdFloor
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem price_cap :
    17 * inverseMax M * P M * EarlyCharge.price M < 12 * z M := by
  have hd := sub_pos.mpr ((sz M).trans (zl M))
  have hp := P_pos M
  have hm := inv_pos M
  have hz := RiseData.zp M
  have hh := mul_pos hd (sub_pos.mpr (zl M))
  have hs : ResiduePair.saving (s M) (z M) (l M) (highResidue M) ≤ 1 := by
    unfold ResiduePair.saving
    exact max_le zero_le_one (sub_le_self _ (div_pos (high_pos M) hh).le)
  have hn : 0 < K M - P M - R M := by
    linarith only [RootFee.gap M,show z M < K M from (E M).ik]
  have hv : P M * (l M - s M) < z M * (K M - P M - R M) := by
    linarith only [RootFee.even M,mul_pos (R_pos M) hn,
      mul_lt_mul_of_pos_left (lk M) hp,mul_lt_mul_of_pos_left (Ps M) hp]
  rw [EarlyCharge.price,← mul_div_assoc,div_lt_iff₀ (ResiduePair.charged M)]
  unfold ResiduePair.S RootFee.price
  linarith only [mul_lt_mul_of_pos_left hv hm,
    mul_le_mul_of_nonneg_left hs (mul_pos hm (mul_pos hp hd)).le]

theorem simple_fifth :
    (z M - e M) * (z M - c M) < (z M - s M) * (z M - r M) * (1 + EarlyCharge.price M) := by
  have ht := EarlyCharge.reading (rc M) (RiseData.cs M) (sz M) (zl M)
    (ResiduePair.charged M)
    (H := ResiduePair.saving (s M) (z M) (l M) (highResidue M)) (ResiduePair.bound M)
  have hc := sub_pos.mpr ((cP M).trans (Pz M))
  have hs := sub_pos.mpr (sz M)
  have hr := ((rb M).trans (bR M)).trans (R_e M)
  have hl := sub_pos.mpr (hr.trans (RootFee.le' M))
  have h₁ : (c M - r M) / (l M - r M) * (l M - e M) ≤ c M - r M := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hr.le _) (sub_pos.mpr (rc M)).le
  change (s M - e M) / (z M - s M) < EarlyCharge.price M +
    ((c M - r M) * EarlyCharge.price M +
      (c M - r M) / (l M - r M) * (l M - e M)) / (z M - c M) at ht
  have h₂ := ht.trans_le
    (add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right h₁ _) hc.le) _)
  field_simp at h₂
  linarith only [h₂]

theorem last :
    17 * P M * (z M - e M) * (z M - P M) <
      z M * (z M - s M) * (17 * inverseMax M * P M + 12 * z M) := by
  have hz := RiseData.zp M
  have hs := sub_pos.mpr (sz M)
  have hp := P_pos M
  have hc := sub_pos.mpr ((cP M).trans (Pz M))
  have hv : 0 < 1 + EarlyCharge.price M := add_pos_of_pos_of_nonneg one_pos
    (EarlyCharge.price_nonneg M)
  have ht : (z M - e M) * (z M - P M) <
      (z M - s M) * inverseMax M * z M * (1 + EarlyCharge.price M) := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [mul_lt_mul_of_pos_right (simple_fifth M) (sub_pos.mpr (Pz M)),
      mul_lt_mul_of_pos_right (fixed M) (mul_pos hs hv)]
  linarith only [mul_lt_mul_of_pos_right ht hp,mul_lt_mul_of_pos_right (price_cap M)
    (mul_pos hz hs)]

end SPR.N9.ThirdFloor
end
