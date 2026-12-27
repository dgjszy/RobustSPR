import SPR.N5.Saturation.Endpoint
import SPR.General.Interface.Blend

/-!
# The exact quintic interface interval

The shifted test is strict at zero for every ratio below the endpoint.
The endpoint itself is attainable with strictness at nonzero frequencies.
-/

namespace SPR.N5.Saturation

open Polynomial General General.WideBoxes General.Interface

variable {K : RawBox 5}

/-- Reversal gives the shifted endpoint in the physical frequency coordinate. -/
theorem shift_endpoint (hs : K.Stable) :
    ∃ f m, Interface.Endpoint K m f ∧ m * K.upper 1 = f.coeff 0 * K.lower 0 := by
  obtain ⟨g, hd, hp, he, hg⟩ := endpoint (RawBox.stable_flip hs)
  obtain ⟨f, hd', ht, hc, h⟩ := inverted (n := 5) hd.le hg
  exact ⟨f, g.coeff 6, ⟨hd', ht, hc.symm ▸ hp, h⟩, by rw [hc]; exact he⟩

/-- A separate ordinary strict quintic is only needed below the endpoint. -/
theorem interval (hs : K.Stable) (h : K.Solved) {r : ℝ} (hr : 0 ≤ r) :
    (∃ d, Fits K r d) ↔ r * K.upper 1 < K.lower 0 := by
  constructor
  · rintro ⟨d, _, hd, _, hf⟩
    exact strict_bound (n := 5) (by decide) hd hf
  intro hl
  obtain ⟨f, m, hf, he⟩ := shift_endpoint hs
  apply blend hs h hf hr
  apply lt_of_mul_lt_mul_right _ ((K.positive 1).le.trans (K.ordered 1))
  linarith only [he, mul_lt_mul_of_pos_left hl hf.2.2.1]

/-- The prescribed ratio on the nonreversed side really is maximal. -/
theorem maximal {g : ℝ[X]} (hd : g.natDegree ≤ 6)
    (h : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a g w) :
    g.coeff 6 * K.upper 4 ≤ g.coeff 5 * K.lower 5 := by
  have hz : ∀ a, K.flip.flip.Contains a → ∀ w : ℝ, 0 < ratioRe a g w := by
    rwa [RawBox.flip_flip]
  exact bound (n := 5) (by decide) hd hz

end SPR.N5.Saturation
