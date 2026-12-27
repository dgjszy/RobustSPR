import SPR.N9.DoubleFour.Chord
import SPR.N9.DoubleFour.Slope

/-!
# Exclusion of 11224455 in a regular physical chart
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain DoubleFour

noncomputable section

variable (L : Layout 5)


/-- Two true lower contacts in cell four contradict the simultaneous 112255 readings. -/
theorem no_four (f : Pin L.D 4 false) (g : Pin L.D 4 true) : False := by
  refine Source.impossible (E := L.geometry)
    ⟨L.width44,L.extra44,L.four_endpoint f g,?_,L.anchor_lt,
      L.extra44_pos.le,L.extra44_lt,L.extra44_mono,?_⟩
  · have h := L.gain
    rw [L.explicit_cost] at h
    exact h
  intro t ht
  rcases ht with rfl|rfl
  · exact L.read44 L.m₁
  exact L.read44 L.m₂


end
end SPR.N9.Crown.Layout


