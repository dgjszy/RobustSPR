import SPR.N9.SixBox.Tree

/-!
# The four-coordinate tree closes in seventeen levels
-/
namespace SPR.N9.SixBox
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 160000000 in
/-- The computation uses natural arithmetic and definitional reduction only. -/
theorem pass : Cell.scan 17 Cell.root = true := by
  decide +kernel

end
end SPR.N9.SixBox
