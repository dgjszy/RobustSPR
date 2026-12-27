import SPR.N9.EarlyCharge.Window

/-!
# An explicit outer share independent of the two earliest weak roots

The three fractional bounds are evaluated with the same bill.
They remove both r and c from the necessary window.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def short :=
  (s M - min 1 (bill M) * R M) /
    (bill M * z M + min 1 (bill M) * (P M - R M))

def atLine (t : ℝ) :=
  s M * (s M + R M * t * (t - 2)) /
    (bill M * (z M * (s M + (bill M - 2 * t) * R M) + s M * (P M - R M)))

def outer := min 1 (min (short M) (min (atLine M 0) (atLine M (1 / 2))))

theorem atLine_gt {t : ℝ} (ht : t ≤ 1 / 2) : U M < atLine M t := by
  have hx : 0 < s M + (bill M - 2 * t) * R M := by
    linarith only [(E M).rs,Ps M,mul_pos (bill_pos M) (R_pos M),
      mul_le_mul_of_nonneg_right ht (R_pos M).le]
  have hd := mul_pos (bill_pos M) (add_pos (mul_pos (RiseData.zp M) hx)
    (mul_pos (RootFee.sp M) (sub_pos.mpr (E M).rs)))
  rw [atLine,lt_div_iff₀ hd,mul_comm]
  exact line M t hx.le

theorem short_gt : U M < short M := by
  have hd := add_pos (mul_pos (bill_pos M) (RiseData.zp M))
    (mul_pos (lt_min one_pos (bill_pos M)) (sub_pos.mpr (E M).rs))
  rw [short,lt_div_iff₀ hd]
  linarith only [truncated M,congrArg (fun x : ℝ => min 1 (bill M) * x) (position M)]

theorem outer_gt : U M < outer M :=
  lt_min (below_one M) (lt_min (short_gt M)
    (lt_min (atLine_gt M (by norm_num)) (atLine_gt M le_rfl)))

/-- No free choice of a share or of r and c remains in these two tests. -/
theorem necessary :
    0 < residual M (outer M) ∧ (s M - e M) / (z M - s M) < limit M (outer M) :=
  both M (outer_gt M).le (min_le_left _ _)

end SPR.N9.EarlyCharge
end
