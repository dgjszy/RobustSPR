import SPR.N9.FifthBox.Cell

/-!
# Internal verification of the three-variable test
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
-- The bound is for kernel evaluation of the complete recursive subdivision.
/-- The tree includes both branches of the price maximum. -/
theorem pass : Cell.scan 22 Cell.root = true := by
  decide +kernel

end
end SPR.N9.FifthBox
