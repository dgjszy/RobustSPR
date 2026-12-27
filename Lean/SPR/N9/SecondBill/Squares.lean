import SPR.N9.SecondBill.Actual

/-!
# Two supporting lines for the last root
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

theorem low_square (hs : spaced P) :
    rebate P (Desk.area P) ≤ P.q^2 * Desk.t P / (2 * P.B) := by
  have hb := P.Bp
  have hh := P.hp
  have hl := P.Lp
  have hv := vp P
  have hd := P.dp
  have hq := P.qp
  have hg := gap_pos P
  have ht := tp P
  have hu := P.Up
  have hz : P.h * P.L * Desk.t P = P.U * gap P := exact_t P
  have he := mul_le_mul_of_nonneg_left (remaining P hs)
    (show 0 ≤ 9 * P.d^2 * t P * P.h * P.L * P.U by positivity)
  have hr := div_le_div_of_nonneg_right he
    (show 0 ≤ 2 * P.q^2 * v P^2 * gap P by positivity)
  rw [rebate]
  apply le_trans (sub_le_sub_left hr _)
  rw [show Desk.t P = P.U * gap P / (P.h * P.L) by
    rw [← hz,mul_div_cancel_left₀ _ (mul_pos hh hl).ne']]
  field_simp
  linarith only [sq_nonneg (P.q^2 * v P * gap P - 3 * P.d * t P * P.h * P.L * P.B)]

end Ledger

end
end SPR.N9.SecondBill
