import SPR.N9.SecondBill.Tests

/-!
# Exact lower-gain payment on either endpoint
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def rebate (F : ℝ) :=
  3 * P.d * t P * P.U / v P -
  9 * P.d^2 * t P * P.h * P.L * P.U * residual P F /
    (2 * P.q^2 * v P^2 * gap P)

def need (F : ℝ) := demand P (P.i / P.V) - P.q / P.V * rebate P F

-- Normalize the product of all positive denominator factors.
set_option maxHeartbeats 1500000 in
theorem lower_eq (l : Bool) (F : ℝ) :
    low P l F = account P l F P.i 1 * 2 * P.q * v P * gap P * tail P l +
      mass P l * tail P l * (2 * P.q * v P * gap P) * (P.q / P.V * rebate P F) := by
  have hq := P.qp
  have hv := vp P
  have hg := gap_pos P
  have hV := P.Vp
  rw [low,diff,short_eq,rebate]
  refine congrArg (account P l F P.i 1 * 2 * P.q * v P * gap P * tail P l + ·) ?_
  field_simp
  ring

theorem lower_price (he : Shift P) (l : Bool) (F : ℝ)
    (h : 0 ≤ low P l F) : need P F ≤ P.q^2 * toll P l F := by
  have hm := mp P he l
  have hn := tail_pos P l
  have hq := P.qp
  have hv := vp P
  have hg := gap_pos P
  rw [lower_eq,read P he _ _ _ _ zero_lt_one,mul_one,mul_one] at h
  apply le_of_mul_le_mul_left _ (show 0 < mass P l * tail P l * (2 * P.q * v P * gap P)
    by positivity)
  rw [need]
  linarith only [h]

end Ledger

end
end SPR.N9.SecondBill
