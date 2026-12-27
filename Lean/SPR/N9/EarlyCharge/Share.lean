import SPR.N9.EarlyCharge.Both

/-!
# Upper bounds for the position inside the second low gap

The quadratic penalty in the first reading can be used at every
supporting line. Neither estimate specializes the first location.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def U := (c M - R M) / (P M - R M)

theorem up : 0 < U M := div_pos (sub_pos.mpr (R_c M)) (sub_pos.mpr (E M).rs)

theorem below_one : U M < 1 :=
  (div_lt_one (sub_pos.mpr (E M).rs)).mpr (sub_lt_sub_right (cP M) _)

theorem position : U M * (P M - R M) = c M - R M :=
  div_mul_cancel₀ _ (sub_pos.mpr (E M).rs).ne'

theorem second_share :
    bill M * z M * U M * R M < s M * (R M - r M) := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (E M).rs).le
  linarith only [second M,congrArg (fun t : ℝ => bill M * z M * t * R M) (position M)]

theorem truncated :
    min 1 (bill M) * c M + bill M * z M * U M < s M := by
  apply lt_of_mul_lt_mul_right _ (R_pos M).le
  linarith only [capped M,second_share M]

theorem line (t : ℝ) (ht : 0 ≤ s M + (bill M - 2 * t) * R M) :
    bill M * (z M * (s M + (bill M - 2 * t) * R M) + s M * (P M - R M)) * U M <
      s M * (s M + R M * t * (t - 2)) := by
  have hv : bill M * c M * R M <
      r M * (s M + (bill M - 2 * t) * R M) + (R M * t)^2 := by
    linarith only [full M,sq_nonneg (r M - R M * t)]
  apply lt_of_mul_lt_mul_right _ (R_pos M).le
  linarith only [mul_lt_mul_of_pos_right hv (RootFee.sp M),
    mul_le_mul_of_nonneg_right (second_share M).le ht,
    congrArg (fun x : ℝ => bill M * R M * s M * x) (position M)]

theorem half_line :
    bill M * (z M * (s M + (bill M - 1) * R M) + s M * (P M - R M)) * U M <
      s M * (s M - 3 * R M / 4) := by
  have h : 0 ≤ s M + (bill M - 2 * (1/2)) * R M := by
    linarith only [(E M).rs,Ps M,mul_pos (bill_pos M) (R_pos M)]
  linarith only [line M (1/2) h]

end SPR.N9.EarlyCharge
end
