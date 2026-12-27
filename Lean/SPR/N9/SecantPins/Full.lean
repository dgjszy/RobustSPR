import SPR.N9.SecantPins.Two
import SPR.N9.Relocate.Extract

/-!
# A two-pin projection common to both directions of the single-end chart
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def slopePrice (t : ℝ) := (t-C.η)*(C.O-t)/((t-C.ρ)*t)

theorem window : slopePrice C C.v < firstRate C ∧ firstRate C ≤ lastRate C ∧
    lastRate C < slopePrice C C.y := by
  refine ⟨?_,ordered C,?_⟩
  · have h := sub_pos.mpr (C.cut_η.trans C.ηv)
    have hm := sub_pos.mpr (ρv C)
    have hp := C.zero_v
    rw [shift_first]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right C.premium.1 (div_pos h hm))
    rw [slopePrice,Layout.oldRate]
    field_simp
  have h := sub_pos.mpr (C.cut_η.trans (C.ηv.trans C.vy))
  have hm := sub_pos.mpr ((ρv C).trans C.vy)
  have hp := C.zero_y
  rw [shift_last]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right C.premium.2 (div_pos h hm)) _
  rw [slopePrice,Layout.oldRate]
  field_simp

/-- The visible data are the true edges and the pins v and y.
The original shifted layout, including its contact evidence, is the index. -/
structure Checks : Prop where
  slopes : slopePrice C C.v < firstRate C ∧ firstRate C ≤ lastRate C ∧
    lastRate C < slopePrice C C.y
  gap : 1 < 2*(C.v-C.π)*(3/C.v+1/(C.y-C.v)+2/(C.δ-C.v))
  free : 0 < budget C
  last : small C C.N →
    (C.F true).eval C.v * (fall C C.n C.N * fall C C.γ C.N) *
      fall C C.δ C.N * norm C C.N < envelope C C.N
  available : 0 < rest C
  bound : demand C * remote C < pressure C * ((jointCap C)^2 * toEnd C C.y)

theorem checks : Checks C :=
  ⟨window C,coarse C,budget_pos C,true_end C,(joint C).1,(joint C).2⟩

open SPR.General Bands

/-- In the reciprocal case the true axes and contacts are inverted before translation. -/
theorem both {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) : ∃ B : Layout, Checks B := by
  have he : Nonempty Layout :=
    h.elim (Relocate.direct_chart R) (Relocate.reciprocal_chart R)
  exact ⟨he.some,checks _⟩

end
end SPR.N9.SecantPins
