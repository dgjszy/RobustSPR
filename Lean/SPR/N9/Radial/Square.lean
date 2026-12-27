import SPR.N9.Radial.Rate

/-!
# The missing part of the charge is one square
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

def boost := Desk.e P / (P.V * (P.q-P.m)) + 1/(2*P.B)

theorem tail :
    t P * P.q - P.h * (Desk.area P - t P * b P) / (2*P.U) ≤
      P.q^2 * (1/(2*P.B)) * Desk.t P := by
  have hh := P.hp
  have hv := P.Up
  have hb := P.Bp
  have ht := tp P
  have hp := P.qp
  have hl : t P * P.B ≤ Desk.area P - t P * b P := by
    rw [Desk.area]
    have hu : t P ≤ Desk.a P := by unfold t Desk.a; linarith only [P.pN]
    have hw : 0 < P.W-P.g := sub_pos.mpr ((P.gp.trans P.lt).trans P.qW)
    have he := mul_le_mul_of_nonneg_right hu hw.le
    unfold Frame.B b Desk.b
    linarith only [he]
  have he := mul_le_mul_of_nonneg_left (lower_t P) (sq_nonneg P.q)
  have hx := mul_le_mul_of_nonneg_left hl (mul_pos (sq_pos_of_pos hh) hb).le
  field_simp
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_right he hv.le,
    hx,mul_nonneg ht.le (sq_nonneg (P.q * P.U - P.h * P.B))]

theorem boost_bound :
    Desk.e P * Desk.t P + (t P * P.q -
      P.h * (Desk.area P - t P * b P) / (2*P.U)) ≤ P.q^2 * boost P * Desk.t P := by
  rw [boost,mul_add,add_mul]
  refine add_le_add ?_ (tail P)
  apply mul_le_mul_of_nonneg_right _ (Desk.tn P)
  have hx := sub_pos.mpr (P.mp.trans P.lt)
  have he : 0 ≤ Desk.e P := sub_nonneg.mpr P.im
  have h₁ : P.V ≤ P.q := sub_le_self _ (P.low.trans P.αi).le
  have h₂ : P.q - P.m ≤ P.q := sub_le_self _ ((P.low.trans P.αi).le.trans P.im)
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos P.Vp hx),sq,mul_comm _ (Desk.e P)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hx.le P.qp.le) he

end Lane

end
end SPR.N9.Radial
