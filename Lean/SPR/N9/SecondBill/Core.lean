import SPR.N9.SecondBill.Cancel
import SPR.N9.Extra.Reject

/-!
# The common part of the two comparisons
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def R₁ := (P.d + P.L) * P.V + P.h * P.L
def Z := P.U * (t P * P.V * P.L + j P * u P * P.d)
def toll (l : Bool) (F : ℝ) := bill P true F (unit P l) / (P.q * allowance P true)

def mass (l : Bool) :=
  Q P l * bound P * P.V^2 * P.h * v P * P.L * E P * R₁ P

theorem cap : 0 < R₁ P := add_pos (mul_pos (add_pos P.dp P.Lp) P.Vp) (mul_pos P.hp P.Lp)

theorem bp : 0 < bound P := by
  rw [budget]
  exact mul_pos (allowance_pos P true) (mul_pos (sq_pos_of_pos P.dp) (sq_pos_of_pos P.Mp))

theorem mp (he : Shift P) (l : Bool) : 0 < mass P l := by
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (mul_pos (qp P he l) (bp P)) (sq_pos_of_pos P.Vp)) P.hp) (vp P)) P.Lp) (hE P)) (cap P)

theorem den_z : Z P = P.h * P.V * P.L * v P * Desk.z P := by
  rw [debit,mul_div_cancel₀ _ (mul_pos (mul_pos (mul_pos P.hp P.Vp) P.Lp) (vp P)).ne']
  rfl

theorem den_k : R₁ P * Extra.credit P = P.h * P.L * P.V := by
  have hh : Extra.credit P = P.h * P.L * P.V / R₁ P := by
    rfl
  rw [hh,mul_div_cancel₀ _ (cap P).ne']

theorem payment (he : Shift P) (l : Bool) (F : ℝ) :
    due P l F 1 * factor P l * P.d^2 * P.M^2 =
      Q P l * bound P * P.q^2 * P.V * v P * toll P l F := by
  have h := allowance_pos P true
  have hq := P.qp
  have hb : bound P = allowance P true * (P.d^2 * P.M^2) := budget P
  rw [scaled P he,hb,toll]
  field_simp

end Ledger

end
end SPR.N9.SecondBill
