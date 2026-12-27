import SPR.N9.PairBridge.Tariff

/-!
# Sign and normalization of the moving part of the bill
-/
namespace SPR.N9.PairBridge
noncomputable section

open SecPair PairJet TwinFee RightEven RightPair

namespace Desk

variable (P : Frame)

theorem base_pos : 0 < Odd.base P.toSpan P.g P.Y P.δ := by
  have h := (base P).trans_gt (unit_pos P)
  rw [lt_div_iff₀ P.pos, zero_mul] at h
  exact pos_of_mul_pos_right h P.qp.le

theorem zn : 0 ≤ z P :=
  div_nonneg (Odd.debit_nonneg P.toSpan P.g P.Y P.i P.δ P.gp P.Yp P.ip
    (P.pN.trans P.Nδ).le P.δq.le) (base_pos P).le

theorem tn : 0 ≤ t P := by
  apply div_nonneg _ (base_pos P).le
  have a := sub_pos.mpr P.gp
  have b := sub_pos.mpr (P.gp.trans P.lt)
  have c := sub_pos.mpr P.Yp
  have d := sub_pos.mpr (P.Yp.trans P.lt)
  have e := sub_pos.mpr (P.pN.trans P.Nδ)
  have f := sub_pos.mpr P.δq
  unfold Odd.linear
  positivity

theorem kp : 0 < k P := by
  have a := P.hp
  have b := P.Lp
  have c := P.Vp
  unfold k unitPrice
  positivity

def value (G τ : ℝ) := z P + G * (1 - z P - τ * t P)

theorem adjust (G τ : ℝ) :
    P.q * Odd.debit P.toSpan P.g P.Y P.i P.δ +
      G * P.q * Odd.slope P.toSpan P.g P.Y P.i P.δ τ =
    P.gap * unit P * value P G τ := by
  have b := base_pos P
  have d := P.pos
  rw [← base]
  unfold value Odd.slope z t
  field_simp
  ring

end Desk

end
end SPR.N9.PairBridge
