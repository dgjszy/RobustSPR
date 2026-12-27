import SPR.N8.Lower445.Coverage
import SPR.N8.Atlas445.Neg
import SPR.N8.Atlas445.Pos

/-!
# The fourth and eighth cuts cannot recur in a translated failure
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


/-- Exclusion of the positive path 011234456 on the whole repeated sequence. -/
theorem noRun {K : Box 8} (u : Shift.Run K) (hc : u.cuts = (4, 8)) : False :=
  impossible_of_checked Atlas445.completePos Atlas445.completeNeg u hc

end
end SPR.N8.Lower445
