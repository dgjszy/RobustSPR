import SPR.N9.Extra.Premium
import SPR.N9.Radial.Ceiling

/-!
# Only the two second-charge inequalities remain in this frame
-/
namespace SPR.N9.Extra
noncomputable section

open Polynomial SecPair PairWidth RightPair RightPair.Odd PairBridge PairBridge.Desk RightEven PairJet TwinFee
open HighBill Radial

variable {P : Frame} {ρ π ξ K : ℝ} {C R : Jet} {D : ℝ[X]} {L : Rates}

/-- The two prices may be certified by different root pairings.
Only the relative value at the last contact is needed to put them together. -/
theorem budget (h : OddData P D ξ K (area P)) (hr : P.α < ρ) (hp : P.α < π)
    (hi : ξ ≤ π)
    (he : Lane.Shift P) (hs' : Table.spaced P) (hf : Table.floor P ≤ area P)
    (hw : P.Readings ρ π L) (hl : L.c ≤ P.α * L.b)
    (hc : Rate P.toSpan C (Lane.boost P + P.beta ρ π / (P.q * P.V))) (hR : Down R)
    (hs : P.compatible R (P.evalP ρ π) (RightPair.scale P.toSpan C ξ))
    (hx : Second P (upper P (area P)) (Lane.boost P)) :
    P.dd true (leg P D K C + P.packet R L) ≤ 0 := by
  have h₀ := hw.balance hr hp hl
  have hu : P.beta ρ π + ξ ≤ P.i := by
    unfold Frame.beta
    linarith only [hr,hi]
  have hg : P.q / P.V ≤ gain P D ξ K := by
    have hv := P.Vp
    have hb := h.gain_bound
    rw [show 1 + P.i / P.V = P.q / P.V by field_simp; unfold Frame.V; ring] at hb
    exact hb
  have h₁ := use_both P hx (Lane.fixed P he hs' hf) (Lane.moving P he hs' hf)
    h₀.weight_nonneg h₀.upper (portion hw hr hp hl) hg h.upper_bound
  have hz := (h.positive hc).le
  have ht : 0 ≤ Lane.boost P := add_nonneg
    (div_nonneg (sub_nonneg.mpr P.im) (mul_pos P.Vp (sub_pos.mpr (P.mp.trans P.lt))).le)
    (div_nonneg zero_le_one (mul_pos (by norm_num) P.Bp).le)
  have h₂ := fee h (hw.positive hr hp).le hu hc (add_nonneg ht
    (div_nonneg (hw.positive hr hp).le (mul_pos P.qp P.Vp).le))
  have h₃ := P.paid h₀ hR hs hz
  rw [Span.dd_add]
  exact (add_le_add (h₂.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ hz) P.Vp.le) P.Up.le)) h₃).trans_eq
    (add_neg_cancel _)

/-- Both interior roots survive. The value and right tangent at q
together with the value at p now contradict the budget. -/
theorem reject (h : OddData P D ξ K (area P)) (hr : P.α < ρ) (hp : P.α < π)
    (hi : ξ ≤ π)
    (he : Lane.Shift P) (hs' : Table.spaced P) (hf : Table.floor P ≤ area P)
    (hw : P.Readings ρ π L) (hl : L.c ≤ P.α * L.b)
    (hc : Rate P.toSpan C (Lane.boost P + P.beta ρ π / (P.q * P.V))) (hR : Down R)
    (hs : P.compatible R (P.evalP ρ π) (RightPair.scale P.toSpan C ξ))
    (hx : Second P (upper P (area P)) (Lane.boost P))
    {a r₁ r₂ : ℝ} (ha : 0 < a) (h₁ : r₁ < P.δ) (h₂ : P.δ < r₂)
    (hid : P.shift P.δ * (leg P D K C + P.packet R L) =
      const a * (P.shift r₁ * P.shift r₂)) : False := by
  have hz := budget h hr hp hi he hs' hf hw hl hc hR hs hx
  have hh := Data.identity P.toSpan hid
  exact (mul_pos (mul_pos ha (sub_pos.mpr h₁)) (sub_pos.mpr h₂)).not_ge
    (hh.symm.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (sub_pos.mpr (P.pN.trans P.Nδ)) (sq_pos_of_pos (sub_pos.mpr P.δq))).le hz))

end
end SPR.N9.Extra
