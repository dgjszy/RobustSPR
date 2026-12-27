import SPR.N9.Crest.Form

/-!
# Signs on both b intervals, including overlap
-/
namespace SPR.N9.Crest
noncomputable section

set_option maxRecDepth 90000

theorem left : check 0 = true := by decide +kernel
theorem right : check 1 = true := by decide +kernel
theorem lower : check 2 = true := by decide +kernel

end
end SPR.N9.Crest
