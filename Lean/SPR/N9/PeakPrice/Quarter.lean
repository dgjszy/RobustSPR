import SPR.N9.PeakPrice.Raw

/-!
# An absolute lower bound for the first upper odd root

Even if the sum of the two low roots is large, the harmonic estimate
implies the needed strict inequality. No assumption about the sign
of a width coefficient beyond the original model is introduced.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem margin (ht : lifted M) (hs : s M + P M ≤ z M) :
    z M - c M < 4 * (s M - c M) := by
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [half_b M ht,second_bill M ht hs]

theorem low_sum (ht : lifted M) (he : 3 * e M ≤ z M) : s M + P M < z M := by
  have hz : 0 < z M := (E M).ip
  have h₁ : 2 * s M < z M := by
    have hp := add_pos hz ((R_pos M).trans (R_e M))
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [odd_harmonic M ht,mul_le_mul_of_nonneg_left he hz.le]
  linarith only [h₁,Ps M]

/-- On the rising branch the first upper odd root must be past a quarter
of the second lower even root. In particular so must P. -/
theorem odd_quarter (ht : lifted M) : z M < 4 * e M := by
  by_contra! he
  have he₀ := (R_pos M).trans (R_e M)
  have hs := low_sum M ht (by linarith only [he,he₀])
  have hc := sub_pos.mpr ((cP M).trans (Pz M))
  have hz : 0 < z M := (E M).ip
  linarith only [low_charge_cap M ht,mul_lt_mul_of_pos_right (margin M ht hs.le) hz,
    mul_le_mul_of_nonneg_right he hc.le]

theorem center (ht : lifted M) : z M < 4 * e M ∧ 4 * P M < 3 * z M :=
  ⟨odd_quarter M ht, upper_quarter M ht⟩

end SPR.N9.PeakPrice
end
