import SPR.N9.RightEven.Ledger

/-!
# One scale for both axes of the reversed pattern
-/
namespace SPR.N9.PairBridge
noncomputable section

open SecPair PairJet TwinFee RightEven RightPair

namespace Desk

variable (P : Frame)

def u := P.p - P.Y

theorem up : 0 < u P := sub_pos.mpr P.Yp

/-- The factor q times X₀ divided by the gap. -/
def unit := P.q * (P.h * P.L) / (u P * P.U)
def fee₀ := u P * P.U * P.fee P.k₀ P.j₀ / (P.q * P.q)
def fee₁ := u P * P.U * P.fee P.k₁ P.j₁ / (P.q * (P.V * (P.h * P.L * P.aggregate)))
def k := unitPrice P.h P.L P.V
def t := Odd.linear P.toSpan P.g P.Y P.δ / Odd.base P.toSpan P.g P.Y P.δ
def z := Odd.debit P.toSpan P.g P.Y P.i P.δ / Odd.base P.toSpan P.g P.Y P.δ

theorem unit_pos : 0 < unit P :=
  div_pos (mul_pos P.qp (mul_pos P.hp P.Lp)) (mul_pos (up P) P.Up)

theorem scale (x : ℝ) :
    unit P * ((1 - x) * fee₀ P + x * fee₁ P) = P.cost x := by
  have h₁ := up P
  have h₂ := P.Up
  have h₃ := P.Vp
  have h₄ := P.hp
  have h₅ := P.Lp
  have h₆ := P.ap
  have h₇ := P.qp
  unfold unit fee₀ fee₁ Frame.cost
  field_simp

theorem base :
    P.q * Odd.base P.toSpan P.g P.Y P.δ / P.gap = unit P := by
  have h₁ := P.Yp
  have a := sub_pos.mpr h₁
  have b := sub_pos.mpr (h₁.trans P.lt)
  have hd := P.pos
  unfold unit u Odd.base Frame.h Frame.L Frame.U
  field_simp
  unfold Span.gap
  ring

end Desk

end
end SPR.N9.PairBridge
