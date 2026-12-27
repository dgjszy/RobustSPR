import SPR.N9.Radial.Lane

/-!
# The normalized linear term and the actual two secants
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

open RightPair

theorem exact_t : P.h * P.L * Desk.t P = vol P := by
  have hp := up P
  have hu := P.Up
  have hh := P.hp
  have hl := P.Lp
  have hx := P.pos
  have hb : Odd.base P.toSpan P.g P.Y P.δ =
      P.gap * (P.h * P.L) / (u P * P.U) := by
    have h := Desk.base P
    change P.q * _ / _ = P.q * (P.h * P.L) / (u P * P.U) at h
    have hq := P.qp
    field_simp at h ⊢
    linarith only [h]
  rw [Desk.t,hb,vol,Odd.linear]
  change P.h * P.L * ((j P * b P + R P * t P * P.U / u P) / _) = _
  field_simp
  unfold j b Desk.b R t u Span.gap Frame.U Frame.h
  ring

theorem lower_t : t P * P.U ≤ P.h * Desk.t P := by
  apply le_of_mul_le_mul_left _ P.Lp
  rw [← mul_assoc P.L P.h,mul_comm P.L P.h,exact_t,vol]
  have he : P.L ≤ P.U := by unfold Frame.L Frame.U; linarith only [P.δq]
  have ht := tp P
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos ht P.Up).le,
    mul_pos (mul_pos P.Up P.hp) (jp P)]

def j₀ := P.p * v₀ P + P.U * (v₀ P + P.q * E P)
def k₀ := P.q * V₀ P + P.U * (V₀ P + P.q * E P)

theorem read_j (he : Shift P) : j₀ P = u P * P.p * v₀ P * J P false := by
  have h := up P
  have a := P.pp
  have s := sub_pos.mpr P.mp
  simp only [j₀,hv P he,J,start,Bool.false_eq_true,if_false,Frame.j₀]
  field_simp

theorem read_k (he : Shift P) : k₀ P = P.U * P.q * V₀ P * K P false := by
  have h := P.Up
  have a := P.qp
  have s := sub_pos.mpr (P.mp.trans P.lt)
  simp only [k₀,hV P he,K,rate,Bool.false_eq_true,if_false,Frame.k₀]
  field_simp

end Lane

end
end SPR.N9.Radial
