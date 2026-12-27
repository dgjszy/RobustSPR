import SPR.N9.SecondBill.Core

/-!
# A common scalar demand with two values of the excess gain
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def demand (x : ℝ) :=
  P.q^2 * (1 + x * (1 - Desk.z P) - Desk.e P * Desk.t P / P.V^2 - Extra.premium P)

def account (l : Bool) (F A B : ℝ) :=
  let z := (due P l F 1 * factor P l * P.d^2 * P.M^2 * P.V * B * P.h * P.L -
    Q P l * bound P * P.q^2 * (P.V^2 * B * P.h * v P * P.L + A * deficit P)) * E P +
    Q P l * bound P * D P^2 * vol P * P.q^2 * B * v P
  z * R₁ P + Q P l * bound P * E P * B * P.h * P.V * P.q *
    (P.q * vol P * v P * P.L + P.V * P.L * Z P)

theorem read (he : Shift P) (l : Bool) (F A B : ℝ) (hb : 0 < B) :
    account P l F A B = mass P l * B *
      (P.q^2 * toll P l F - demand P (A / (P.V * B))) := by
  have hv := P.Vp
  have hq := P.qp
  have hr := cap P
  have hk : Extra.credit P = P.h * P.L * P.V / R₁ P :=
    by rw [← den_k P,mul_div_cancel_left₀ _ hr.ne']
  rw [account,payment P he,← exact_t,den_z,← show E P * Desk.e P = _ from he,
    mass,demand,Extra.premium,hk,deficit]
  field_simp
  ring

end Ledger

end
end SPR.N9.SecondBill
