import SPR.N8.Reverse567.Order

/-!
# Nonnegative ordinary coefficients before any translation
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def e2 (B : Frame) :=
  B.f * (B.ρ * B.π + (B.ρ + B.π) * (B.γ + B.δ) + B.γ * B.δ) -
    (B.α * B.i + (B.α + B.i) * (B.Y + B.O) + B.Y * B.O)

def e3 (B : Frame) := B.α+B.i+B.Y+B.O-B.f*(B.ρ+B.π+B.γ+B.δ)

def d2 (B : Frame) := B.G*(B.ξ+B.A+B.N)-B.g*(B.η+B.k+B.n)

/-- The reciprocal chart keeps a possibly nonzero degree-four width. -/
structure Coefficients (B : Frame) : Prop where
  even2 : 0 ≤ B.e2
  even3 : 0 ≤ B.e3
  even4 : 1 ≤ B.f
  odd2 : 0 ≤ B.d2
  odd3 : B.G ≤ B.g

set_option maxHeartbeats 700000 in
-- Coefficient extraction expands all five quartic and four cubic samples.
/-- Five scalar readings suffice to identify the coefficients of the quartic,
without equating its two leading amplitudes. -/
theorem coefficients {d e : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (oddEq : ∀ t, B.D t = d 0 + d 1 * t + d 2 * t ^ 2 + d 3 * t ^ 3)
    (evenEq : ∀ t, B.E t = e 0 + e 1 * t + e 2 * t ^ 2 + e 3 * t ^ 3 + e 4 * t ^ 4)
      : B.Coefficients := by
  have d₀ := oddEq 0
  have d₁ := oddEq 1
  have d₂ := oddEq 2
  have d₃ := oddEq 3
  have e₀ := evenEq 0
  have e₁ := evenEq 1
  have e₂ := evenEq 2
  have e₃ := evenEq 3
  have e₄ := evenEq 4
  unfold D Layout.lowH Layout.highH at d₀ d₁ d₂ d₃
  unfold E Layout.lowE Layout.highE at e₀ e₁ e₂ e₃ e₄
  constructor
  · unfold e2
    linarith only [e₀,e₁,e₂,e₃,e₄,he 2]
  · unfold e3
    linarith only [e₀,e₁,e₂,e₃,e₄,he 3]
  · linarith only [e₀,e₁,e₂,e₃,e₄,he 4]
  · unfold d2
    linarith only [d₀,d₁,d₂,d₃,hd 2]
  · linarith only [d₀,d₁,d₂,d₃,hd 3]

end Frame

end
end SPR.N8.Reverse567
