import SPR.N9.SecondBill.LowerPrice

/-!
# Moving rebate at the two extremes
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def cut (F : ℝ) :=
  2 * P.q * t P^2 * P.U / (P.g * u P) -
  2 * P.h * t P^2 * P.U * residual P F / (P.g^2 * u P^2)

def root := P.q^2 * P.d * ratio P * Desk.t P / (2 * P.V * P.g^2)

def ask (F : ℝ) := demand P (P.d * (F-P.g^2) / (P.V * P.g^2)) -
  root P - b P / P.V * cut P F

def multiplier (l : Bool) := mass P l * both P l * 2 * P.g^2 * u P^2

theorem root_pay :
    2 * P.V * P.g^2 * space P * root P = P.q^2 * P.d * t P * H P * Desk.t P := by
  have hg := Desk.gp P
  have hv := P.Vp
  have hw := denom P
  unfold root ratio
  field_simp

theorem cut_pay (F : ℝ) :
    P.g^2 * u P^2 * cut P F =
      2 * t P^2 * P.U * (P.q * P.g * u P - P.h * residual P F) := by
  have hg := Desk.gp P
  have hu := up P
  unfold cut
  field_simp

-- Undo the upper test's common positive denominator.
set_option maxHeartbeats 500000 in
theorem root_eq (l : Bool) :
    Y P l * bound P * P.q^2 * P.d * t P * H P^2 * vol P * P.V * v P * E P * R₁ P * u P^2 =
      multiplier P l * root P := by
  simp only [multiplier,mass_eq,← exact_t]
  linear_combination
    -(Y P l * H P * bound P * P.V * P.h * P.L * v P * E P * R₁ P * u P^2) * root_pay P

-- Only the two nonconstant terms of the tangent require expansion.
set_option maxHeartbeats 500000 in
theorem cut_eq (l : Bool) (F : ℝ) :
    Y P l * space P * bound P * b P * P.U *
      (4 * t P^2 * (P.q * P.g * H P * u P - P.h * delta P F)) * P.h * P.V *
        v P * P.L * E P * R₁ P = multiplier P l * (b P / P.V * cut P F) := by
  have hv := P.Vp
  simp only [multiplier,mass_eq,diff]
  rw [div_mul_eq_mul_div, ← mul_div_assoc,eq_div_iff hv.ne']
  linear_combination
    -(2 * Y P l * space P * H P * bound P * b P * P.V^2 * P.h * v P *
      P.L * E P * R₁ P) * cut_pay P F

end Ledger

end
end SPR.N9.SecondBill
