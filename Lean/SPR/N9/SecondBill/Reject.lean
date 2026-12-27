import SPR.N9.SecondBill.Payment

/-!
# Exclude the reversed pair without a comparison hypothesis
-/
namespace SPR.N9.SecondBill
noncomputable section

open Polynomial SecPair PairWidth RightPair RightPair.Odd PairBridge PairBridge.Desk RightEven PairJet TwinFee
open HighBill Radial

variable {P : Frame} {ρ π ξ K : ℝ} {C R : Jet} {D : ℝ[X]} {L : Rates}

/-- Both interior roots survive. The value and right tangent at q
together with the value at p now contradict the budget. -/
theorem reject (h : OddData P D ξ K (area P)) (hr : P.α < ρ) (hp : P.α < π)
    (hi : ξ ≤ π)
    (he : Lane.Shift P) (hs' : Table.spaced P) (hf : Table.floor P ≤ area P)
    (hw : P.Readings ρ π L) (hl : L.c ≤ P.α * L.b)
    (hc : Rate P.toSpan C (Lane.boost P + P.beta ρ π / (P.q * P.V))) (hR : Down R)
    (hs : P.compatible R (P.evalP ρ π) (RightPair.scale P.toSpan C ξ))
    {a r₁ r₂ : ℝ} (ha : 0 < a) (h₁ : r₁ < P.δ) (h₂ : P.δ < r₂)
    (hid : P.shift P.δ * (leg P D K C + P.packet R L) =
      const a * (P.shift r₁ * P.shift r₂)) : False := by
  exact Extra.reject h hr hp hi he hs' hf hw hl hc hR hs
    (Ledger.second P he hs' hf) ha h₁ h₂ hid

end
end SPR.N9.SecondBill
