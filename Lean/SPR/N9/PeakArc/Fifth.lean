import SPR.N9.PeakArc.Retain
import SPR.N9.PeakBand.Forced

/-!
# Fifth-point constraint from the original shifted high product

Take the secant extrapolation to e as the first price if it is at least
the value at f. Otherwise use the value at f. The bound remains strict
in both cases.
-/

noncomputable section
namespace SPR.N9.PeakArc
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

def amount := max 0 (-slopeψ M) * (f M - e M) / ψ M (f M)

theorem amount_nonneg : 0 ≤ amount M :=
  div_nonneg (mul_nonneg (le_max_left _ _) (sub_pos.mpr ((ev M).trans (vf M))).le)
    (ψ_pos M (fl M)).le

theorem record :
    (s M - e M) < (z M - e M) * ((c M - r M) / (z M - r M) *
      ((f M - s M) / (f M - c M))) + (z M - s M) * amount M := by
  let B := ψ M (v M)
  let C := ψ M (f M)
  let A := C + max 0 (-slopeψ M) * (f M - e M)
  have h₁ := sub_pos.mpr ((ev M).trans (vf M))
  have h₂ := sub_pos.mpr (vf M)
  have h₃ := sub_pos.mpr ((ev M).trans (vi M))
  have hc : 0 < C := ψ_pos M (fl M)
  have hl : C ≤ A := le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) h₁.le)
  have ha := hc.trans_le hl
  have hh : (f M - e M) * B - (v M - e M) * C ≤ (f M - v M) * A := by
    unfold A C B
    linarith only [congrArg (fun x : ℝ => x * (f M - e M)) (high_gap M),
      mul_le_mul_of_nonneg_left (le_max_right 0 (-slopeψ M)) (mul_pos h₂ h₁).le]
  have hq := retain (rc M) (RiseData.cs M) (sv M) (ev M) (vi M)
    ((ig M).trans (gf M)) ha hc hh (FifthGain.strict M)
  rw [min_eq_right ((div_le_one ha).mpr hl),div_mul_eq_mul_div,div_lt_div_iff₀ ha h₃] at hq
  unfold A C at hq
  rw [amount, ← sub_lt_iff_lt_add',← mul_div_assoc (z M - s M),lt_div_iff₀ (ψ_pos M (fl M))]
  linarith only [hq]

/-- If the high factor rises, the fraction saved is strictly below
the uncorrected share, since s is to the right of c. -/
theorem rise_record (ht : rise M) :
    s M - e M < (z M - e M) * ((c M - r M) / (z M - r M) *
      ((f M - s M) / (f M - c M))) := by
  have hs : 0 ≤ slopeψ M :=
    sub_nonneg.mpr ((one_le_div (mul_pos (sub_pos.mpr ((vf M).trans (fl M)))
      (sub_pos.mpr (fl M)))).mpr ht)
  simpa only [amount,max_eq_left (neg_nonpos.mpr hs),zero_mul,zero_div,
    mul_zero,add_zero] using record M

end SPR.N9.PeakArc
end
