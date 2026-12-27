import SPR.N8.TailPeak.Polys

/-!
# Positive coefficient checks for the wide range
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

theorem wide0_0 : checked (box wide ⟨0,10,24⟩) (small wide 0) = true := by
  decide +kernel
theorem wide0_1 : checked (box wide ⟨0,10,24⟩) (small wide 1) = true := by
  decide +kernel
theorem wide0_2 : checked (box wide ⟨0,10,24⟩) (small wide 2) = true := by
  decide +kernel
theorem wide0_3 : checked (box wide ⟨0,10,24⟩) (large wide) = true := by
  decide +kernel

theorem wide1_0 : checked (box wide ⟨10,11,24⟩) (small wide 0) = true := by
  decide +kernel
theorem wide1_1 : checked (box wide ⟨10,11,24⟩) (small wide 1) = true := by
  decide +kernel
theorem wide1_2 : checked (box wide ⟨10,11,24⟩) (small wide 2) = true := by
  decide +kernel
theorem wide1_3 : checked (box wide ⟨10,11,24⟩) (large wide) = true := by
  decide +kernel

theorem wide2_0 : checked (box wide ⟨11,12,24⟩) (small wide 0) = true := by
  decide +kernel
theorem wide2_1 : checked (box wide ⟨11,12,24⟩) (small wide 1) = true := by
  decide +kernel
theorem wide2_2 : checked (box wide ⟨11,12,24⟩) (small wide 2) = true := by
  decide +kernel
theorem wide2_3 : checked (box wide ⟨11,12,24⟩) (large wide) = true := by
  decide +kernel

theorem wide3_0 : checked (box wide ⟨12,14,24⟩) (small wide 0) = true := by
  decide +kernel
theorem wide3_1 : checked (box wide ⟨12,14,24⟩) (small wide 1) = true := by
  decide +kernel
theorem wide3_2 : checked (box wide ⟨12,14,24⟩) (small wide 2) = true := by
  decide +kernel
theorem wide3_3 : checked (box wide ⟨12,14,24⟩) (large wide) = true := by
  decide +kernel

theorem wide4_0 : checked (box wide ⟨14,24,24⟩) (small wide 0) = true := by
  decide +kernel
theorem wide4_1 : checked (box wide ⟨14,24,24⟩) (small wide 1) = true := by
  decide +kernel
theorem wide4_2 : checked (box wide ⟨14,24,24⟩) (small wide 2) = true := by
  decide +kernel
theorem wide4_3 : checked (box wide ⟨14,24,24⟩) (large wide) = true := by
  decide +kernel

end Test

end
end SPR.N8.TailPeak
