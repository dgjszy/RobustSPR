import SPR.N9.HighBill.Terms

/-!
# Return the cleared comparisons to their original units
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair

namespace Table
variable (P : Frame)

def allowance (two : Bool) :=
  if two then P.V * (P.h * P.L * P.aggregate) else P.q

def price (two : Bool) :=
  P.d * P.q * allowance P two * (1 - Desk.z P) / (P.V * P.g^2)

theorem convert (two : Bool) {X A : ℝ} (hx : 0 ≤ test P two X A) :
    price P two * A ≤ X / (P.q * P.V * P.p * side P two) := by
  have hd := P.dp
  have hq := P.qp
  have hv := vp P
  have hV := P.Vp
  have hl := P.Lp
  have hg := Desk.gp P
  have hp := P.pp
  have hh := P.hp
  have hm := P.Mp
  cases two
  · simp only [test, Bool.false_eq_true, if_false,deficit] at hx
    simp only [price,allowance,side,Bool.false_eq_true,if_false]
    field_simp
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hh hl) hV)
    linarith only [hx]
  simp only [test,if_true,budget,deficit] at hx
  simp only [price,allowance,side,if_true]
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos (mul_pos hh hl) hV) hd)
    (sq_pos_of_pos hm))
  linarith only [hx]

end Table

end
end SPR.N9.HighBill
