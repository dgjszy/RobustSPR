import SPR.N9.Extra.Debit

/-!
# Charge the undiscarded part on the same scale
-/
namespace SPR.N9.Extra
noncomputable section

open Polynomial SecPair PairWidth RightPair RightPair.Odd PairBridge PairBridge.Desk RightEven PairJet TwinFee

variable {P : Frame} {D : ℝ[X]} {ξ K A : ℝ} (h : OddData P D ξ K A)
include h

theorem fee {β : ℝ} (hβ : 0 ≤ β) (he : β + ξ ≤ P.i) {C : Jet} {σ : ℝ} (hc : Rate P.toSpan C σ) (hs : 0 ≤ σ) :
    P.dd true (leg P D K C) ≤
      unit P * (value P (gain P D ξ K) σ - β * z P / P.q) * RightPair.scale P.toSpan C ξ / P.V / P.U := by
  have h₁ := discount P.toSpan P.g P.Y P.i P.δ ξ hβ h.low.le he hc hs P.gp P.Yp
    (P.pN.trans P.Nδ).le P.δq.le h.coeff h.degree h.lead
    (h.low.trans (h.start.trans_lt h.mid)) (h.high.trans P.gp)
    (P.low.trans P.αi).le h.mid h.start
  refine h₁.trans_eq ?_
  have h₂ := adjust P (gain P D ξ K) σ
  rw [show gain P D ξ K * P.q = omega P D ξ K by
    rw [Desk.gain,div_mul_cancel₀ _ P.qp.ne']] at h₂
  unfold omega at h₂
  have h₃ : P.q * Odd.debit P.toSpan P.g P.Y P.i P.δ =
      P.gap * unit P * z P := by
    rw [← Desk.base,z]
    have hh := Desk.base_pos P
    have hd := P.pos
    field_simp
  have h₄ : (P.q-β) * Odd.debit P.toSpan P.g P.Y P.i P.δ +
      D.eval P.q / (P.q * (P.q-ξ) * (P.q-K)) * Odd.slope P.toSpan P.g P.Y P.i P.δ σ =
      P.gap * unit P * (value P (gain P D ξ K) σ - β*z P/P.q) := by
    apply mul_left_cancel₀ P.qp.ne'
    rw [show P.q * (P.gap * unit P * (value P (gain P D ξ K) σ - β*z P/P.q)) =
      P.q * (P.gap * unit P * value P (gain P D ξ K) σ) - β*(P.gap * unit P * z P) by
        have := P.qp
        field_simp]
    linarith only [congrArg (P.q * ·) h₂,congrArg (β * ·) h₃]
  rw [h₄]
  have hv := P.Vp
  have hu := P.Up
  have hd := P.pos
  change (_ / P.V / P.U) / P.gap = _
  field_simp

end
end SPR.N9.Extra
