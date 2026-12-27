import SPR.N9.PairBridge.Gain

/-!
# Apply the actual odd gain at the same positive terminal scale
-/
namespace SPR.N9.PairBridge
noncomputable section

open Polynomial SecPair PairJet TwinFee RightEven RightPair PairWidth

namespace Desk

variable (P : Frame)

def leg (D : ℝ[X]) (K : ℝ) (C : Jet) :=
  Odd.cross P.toSpan P.g P.Y P.δ C * Odd.paid P.toSpan D K P.i

namespace OddData
variable {P : Frame} {D : ℝ[X]} {ξ K A : ℝ} (h : OddData P D ξ K A)
include h

theorem fee {C : Jet} {σ : ℝ} (hc : Rate P.toSpan C σ) (hs : 0 ≤ σ) :
    P.dd true (leg P D K C) ≤
      unit P * value P (gain P D ξ K) σ * RightPair.scale P.toSpan C ξ / P.V / P.U := by
  have h₁ := Odd.normalize P.toSpan P.g P.Y P.i P.δ ξ hc hs P.gp P.Yp
    (P.pN.trans P.Nδ).le P.δq.le h.coeff h.degree h.lead
    (h.low.trans (h.start.trans_lt h.mid)) (h.high.trans P.gp)
    (P.low.trans P.αi).le h.mid h.start
  refine h₁.trans_eq ?_
  have h₂ := adjust P (gain P D ξ K) σ
  rw [show gain P D ξ K * P.q = omega P D ξ K by
    rw [gain,div_mul_cancel₀ _ P.qp.ne']] at h₂
  unfold omega at h₂
  rw [h₂]
  have hv := P.Vp
  have hu := P.Up
  have hd := P.pos
  change (_ / P.V / P.U) / P.gap = _
  field_simp

theorem positive {C : Jet} {σ : ℝ} (hc : Rate P.toSpan C σ) :
    0 < RightPair.scale P.toSpan C ξ :=
  div_pos (mul_pos hc.pos (sub_pos.mpr (h.start.trans_lt (P.ip.trans P.lt)))) P.qp

end OddData
end Desk

end
end SPR.N9.PairBridge
