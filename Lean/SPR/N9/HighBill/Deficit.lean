import SPR.N9.HighBill.Desk

/-!
# Eliminate the gap without expanding the five-variable polynomials
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven RightPair SecPair

namespace Table
variable (P : Frame)

theorem debit :
    Desk.z P = P.U * (t P * P.V * P.L + j P * u P * P.d) /
      (P.h * P.V * P.L * v P) := by
  have hu := up P
  have hv := vp P
  have hU := P.Up
  have hV := P.Vp
  have hh := P.hp
  have hL := P.Lp
  have hd := P.pos
  have hz : Odd.base P.toSpan P.g P.Y P.δ = P.gap * (P.h * P.L) / (u P * P.U) := by
    have h := Desk.base P
    rw [Desk.unit] at h
    have hq := P.qp
    change _ = P.q * _ / (u P * P.U) at h
    field_simp at h ⊢
    linarith only [h]
  rw [Desk.z,hz]
  have he : Odd.debit P.toSpan P.g P.Y P.i P.δ =
      j P * b P / P.V + R P * t P * P.U / (u P * v P) := rfl
  rw [he]
  field_simp
  unfold v u R j b Desk.b Frame.U Frame.V Frame.d Frame.L t Span.gap
  ring

theorem rem :
    P.h * P.V * P.L * v P - P.U * (t P * P.V * P.L + j P * u P * P.d) = deficit P := by
  have hq := mul_pos (mul_pos (mul_pos P.hp P.Vp) P.Lp) (vp P)
  rw [deficit,debit,mul_sub,mul_one,mul_div_cancel₀ _ hq.ne']

theorem budget :
    bound P = P.V * (P.h * P.L * P.aggregate) * (P.d^2 * P.M^2) := by
  have hu := P.hp
  have hd := P.dp
  have hm := P.Mp
  have hl := P.Lp
  have hv := P.Vp
  unfold bound Frame.aggregate Frame.c' Frame.c RightPair.last
  rw [add_zero,add_zero,add_zero]
  field_simp
  ring

end Table

end
end SPR.N9.HighBill
