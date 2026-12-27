import SPR.N8.TailPeak.Polys

/-!
# Positive coefficient checks for the slow range
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

theorem slow0_0 : checked (box slow ⟨0,1,3⟩) (small slow 0) = true := by
  decide +kernel
theorem slow0_1 : checked (box slow ⟨0,1,3⟩) (small slow 1) = true := by
  decide +kernel
theorem slow0_2 : checked (box slow ⟨0,1,3⟩) (small slow 2) = true := by
  decide +kernel
theorem slow0_3 : checked (box slow ⟨0,1,3⟩) (large slow) = true := by
  decide +kernel

theorem slow1_0 : checked (box slow ⟨2,3,6⟩) (small slow 0) = true := by
  decide +kernel
theorem slow1_1 : checked (box slow ⟨2,3,6⟩) (small slow 1) = true := by
  decide +kernel
theorem slow1_2 : checked (box slow ⟨2,3,6⟩) (small slow 2) = true := by
  decide +kernel
theorem slow1_3 : checked (box slow ⟨2,3,6⟩) (large slow) = true := by
  decide +kernel

theorem slow2_0 : checked (box slow ⟨1,2,2⟩) (small slow 0) = true := by
  decide +kernel
theorem slow2_1 : checked (box slow ⟨1,2,2⟩) (small slow 1) = true := by
  decide +kernel
theorem slow2_2 : checked (box slow ⟨1,2,2⟩) (small slow 2) = true := by
  decide +kernel
theorem slow2_3 : checked (box slow ⟨1,2,2⟩) (large slow) = true := by
  decide +kernel

end Test

end
end SPR.N8.TailPeak
