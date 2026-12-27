import SPR.N9.Radial.Tip

/-!
# Income is sufficient to extend the tangent beyond its floor
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

def gain (two : Bool) :=
  u P * P.U * width P two / (Desk.a P * P.gap)

theorem small_rate (two : Bool) :
    1/P.U ≤ K P two ∧ 1/P.U ≤ J P two := by
  have hs : 0 ≤ rate P two ∧ 0 ≤ Table.start P two := by
    cases two
    · exact ⟨P.base.slope,P.base.sec⟩
    exact ⟨P.more.slope,P.more.sec⟩
  have ht : u P ≤ P.U := by unfold u Frame.U; linarith only [P.lt]
  exact ⟨le_add_of_nonneg_right hs.1,(one_div_le_one_div_of_le (up P) ht).trans
    (le_add_of_nonneg_right (mul_nonneg (div_pos P.Up (up P)).le hs.2))⟩

theorem gain_lower (two : Bool) : P.h / (2 * P.U) ≤ gain P two := by
  obtain ⟨ha,hb⟩ := small_rate P two
  have hx : P.gap / P.U ≤ width P two := by
    have ht := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_pos.mpr P.Nq).le)
      (mul_le_mul_of_nonneg_left hb (sub_pos.mpr P.pN).le)
    apply le_trans _ ht
    unfold Span.gap
    exact le_of_eq (by ring)
  have h := P.hp
  have u₀ := up P
  have h₀ := P.Up
  have a := Desk.ap P
  have d := P.pos
  rw [gain,le_div_iff₀ (mul_pos a d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (mul_pos u₀ h₀).le)
  have hs : P.h ≤ u P := by unfold Frame.h u; linarith only [P.gp]
  have hv : Desk.a P ≤ 2*P.U := by
    unfold Desk.a Frame.U
    linarith only [P.Nq,P.Yg,P.gp,P.lt]
  field_simp
  linarith only [mul_le_mul hs hv a.le u₀.le]

theorem increment (two : Bool) (F G : ℝ) :
    bill P two F (Desk.a P) - bill P two G (Desk.a P) =
      gain P two * (F-G) := by
  have hx : Desk.a P - t P = P.N-P.p := by unfold Desk.a t; ring
  have hy : b P - Desk.a P = P.q-P.N := by unfold Desk.a b Desk.b; ring
  simp only [bill,charge,hx,hy,span,gain,width]
  have h := Desk.ap P
  have g := P.pos
  field_simp
  ring

theorem actual (two : Bool) :
    bill P two (Desk.area P) (Desk.a P) =
    u P * P.U * P.fee (rate P two) (Table.start P two) := by
  have ha := Desk.ap P
  rw [bill,charge,Desk.area,mul_div_cancel_left₀ _ ha.ne',span]
  change _ = u P * P.U * TwinFee.toll _ _ (K P two) (J P two) _
  have hd := P.pos
  unfold TwinFee.toll
  field_simp
  unfold Desk.a b Desk.b t Frame.B Span.gap
  ring

end Lane

end
end SPR.N9.Radial
