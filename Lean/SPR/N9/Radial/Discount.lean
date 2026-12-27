import SPR.N9.Radial.Upper

/-!
# Separate the remote-pole and displacement deductions
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

theorem deduction (hf : Table.floor P ≤ Desk.area P) :
    P.q^2 * Desk.value P (Desk.upper P (Desk.area P)) (boost P) ≤
      expense₁ P (Desk.area P) := by
  have he : 0 ≤ Desk.e P := sub_nonneg.mpr P.im
  have hx := sub_pos.mpr (P.mp.trans P.lt)
  have h₁ : P.V ≤ P.q := sub_le_self _ (P.low.trans P.αi).le
  have h₂ : P.q - P.m ≤ P.q := sub_le_self _ ((P.low.trans P.αi).le.trans P.im)
  let r := Desk.e P / (P.V * (P.q-P.m))
  have hn : 0 ≤ r := div_nonneg he (mul_pos P.Vp hx).le
  have h₃ : Desk.e P ≤ P.q^2 * r := by
    rw [show r = Desk.e P / (P.V * (P.q-P.m)) from rfl,← mul_div_assoc,le_div_iff₀ (mul_pos P.Vp hx),sq,
      mul_comm _ (Desk.e P)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hx.le P.qp.le) he
  have hu := le_mul_of_one_le_left hn (excess P hf)
  have h₄ : Desk.e P + P.q^2 * (drift P * t P / 2) ≤
      P.q^2 * (Desk.upper P (Desk.area P) * boost P) := by
    rw [boost,mul_add,mul_add]
    exact add_le_add (h₃.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg P.q)))
      (mul_le_mul_of_nonneg_left (remote P) (sq_nonneg P.q))
  have h := mul_le_mul_of_nonneg_right h₄ (Desk.tn P)
  rw [tilt] at h
  rw [expense₁,Desk.value,tilt]
  linarith only [h]

theorem rising (hs : spaced P) (hf : Table.floor P ≤ Desk.area P) :
    expense₁ P (Desk.area P) - expense₁ P (Table.floor P) ≤
    bill P false (Desk.area P) (Desk.a P) - bill P false (Table.floor P) (Desk.a P) := by
  have hh := capacity P false hs
  have he : P.q^2 * income P false = gain P false := by
    have h₁ := P.qp
    have h₂ := Desk.ap P
    have h₃ := P.pos
    simp only [income,allowance,Bool.false_eq_true,if_false,gain]
    field_simp
  have hm : expense P = drift P * (1 - Desk.z P) := by unfold expense drift; ring
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg P.q))
    (sub_nonneg.mpr hf)
  rw [he,hm] at hn
  rw [increment,expense₁,expense₁]
  linarith only [hn]

end Lane

end
end SPR.N9.Radial
