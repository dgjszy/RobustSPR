import SPR.N9.SecondBill.Squares

/-!
# A square after discarding the positive part of the intercept
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

theorem high_square (hs : spaced P) :
    cut P (Desk.area P) ≤ P.q^2 * Desk.t P / (2 * P.B) := by
  have hb := P.Bp
  have hh := P.hp
  have hv := up P
  have hg := Desk.gp P
  have hq := P.qp
  have ht := tp P
  have hu := P.Up
  have he := mul_le_mul_of_nonneg_left (remaining P hs)
    (show 0 ≤ 2 * P.h * t P^2 * P.U by positivity)
  have hr := div_le_div_of_nonneg_right he (show 0 ≤ P.g^2 * u P^2 by positivity)
  rw [cut]
  apply le_trans (sub_le_sub_left hr _)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((div_le_iff₀' hh).mpr (lower_t P)) (sq_nonneg P.q))
    (show 0 ≤ 2 * P.B by positivity))
  field_simp
  linarith only [sq_nonneg (P.q * P.g * u P - 2 * P.h * t P * P.B)]

end Ledger

end
end SPR.N9.SecondBill
