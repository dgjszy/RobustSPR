import SPR.N9.PairBridge.Cover

/-!
# No simultaneous positive divided difference with the two ordinary widths
-/
namespace SPR.N9.PairBridge
noncomputable section

open Polynomial SecPair PairJet TwinFee RightEven RightPair PairWidth

namespace Desk

variable {P : Frame} {ρ π ξ K A τ : ℝ} {C R : Jet} {D : ℝ[X]} {L : Rates}

/-- The two prices may be certified by different root pairings.
Only the relative value at the last contact is needed to put them together. -/
theorem budget (hd : P.d = 1) (h : OddData P D ξ K A) (hr : P.α < ρ) (hp : P.α < π)
    (ht : 0 ≤ τ) (hw : P.Readings ρ π L) (hl : L.c ≤ P.α * L.b)
    (hc : Rate P.toSpan C (τ + P.beta ρ π / P.q^2)) (hR : Down R)
    (hs : P.compatible R (P.evalP ρ π) (RightPair.scale P.toSpan C ξ))
    (hx : Cover P (upper P A) τ) :
    P.dd true (leg P D K C + P.packet R L) ≤ 0 := by
  have h₀ := hw.balance hr hp hl
  have hi : P.beta ρ π ≤ P.i := by
    unfold Frame.beta
    linarith only [hr,P.low,hp]
  have h₁ := Cover.pays hx h₀.weight_nonneg h₀.upper (hw.portion hr hp hl hd)
    hi h.gain_bound h.upper_bound ht
  have hz := (h.positive hc).le
  have h₂ := h.fee hc (add_nonneg ht
    (div_nonneg (hw.positive hr hp).le (sq_nonneg P.q)))
  have h₃ := P.paid h₀ hR hs hz
  rw [Span.dd_add]
  exact (add_le_add (h₂.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ hz) P.Vp.le) P.Up.le)) h₃).trans_eq
    (add_neg_cancel _)

/-- Both interior roots survive. The value and right tangent at q
together with the value at p now contradict the budget. -/
theorem reject (hd : P.d = 1) (h : OddData P D ξ K A) (hr : P.α < ρ) (hp : P.α < π)
    (ht : 0 ≤ τ) (hw : P.Readings ρ π L) (hl : L.c ≤ P.α * L.b)
    (hc : Rate P.toSpan C (τ + P.beta ρ π / P.q^2)) (hR : Down R)
    (hs : P.compatible R (P.evalP ρ π) (RightPair.scale P.toSpan C ξ))
    (hx : Cover P (upper P A) τ)
    {a r₁ r₂ : ℝ} (ha : 0 < a) (h₁ : r₁ < P.δ) (h₂ : P.δ < r₂)
    (he : P.shift P.δ * (leg P D K C + P.packet R L) =
      const a * (P.shift r₁ * P.shift r₂)) : False := by
  have hz := budget hd h hr hp ht hw hl hc hR hs hx
  have hh := Data.identity P.toSpan he
  exact (mul_pos (mul_pos ha (sub_pos.mpr h₁)) (sub_pos.mpr h₂)).not_ge
    (hh.symm.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (sub_pos.mpr (P.pN.trans P.Nδ)) (sq_pos_of_pos (sub_pos.mpr P.δq))).le hz))

end Desk

end
end SPR.N9.PairBridge
