import SPR.N9.CommonCubic.Six

/-!
# Simultaneous necessary conditions on both physical readings
-/
namespace SPR.N9.CommonCubic
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

open SPR.General Bands

/-- Tests expressed solely in terms of actual axes and contact positions. -/
structure Tests : Prop where
  opposite : retained C * lowF C * (-(C.H false).eval C.v) <
    (C.F false).eval C.v * maximum C * highH C
  positive : 0 < scale C ∧ 0 < early C ∧ 0 < late C ∧ 0 < inner C
  slope : scale C * (sumRoot C + first C - last C - middle C) =
    early C + late C + inner C
  initial : scale C * raw C C.ρ (-left C.ρ C.v) = rebuilt C (-left C.ρ C.v)
  outer : scale C * sixth C = rebuilt C (right C.y C.v)

theorem tests : Tests C :=
  ⟨physical C,⟨scale_pos C,early_pos C,late_pos C,inner_pos C⟩,joint C,read_low C,read_six C⟩

/-- The direct or inverted chart satisfies every test in one and the same layout. -/
theorem both {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) :
    ∃ B : Layout, Conditions B ∧ 0 < unspent B ∧
      demand B * load B < pressure B * ((commonCap B)^2 * toEnd B B.y) ∧ Tests B := by
  obtain ⟨B,hB,hu,hm⟩ := both_shared R h
  exact ⟨B,hB,hu,hm,tests B⟩

end
end SPR.N9.CommonCubic
