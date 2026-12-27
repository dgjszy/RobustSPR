import SPR.N8.Upper566.Apply
import SPR.N8.Atlas566.All

/-!
# Exclusion of the positive word 011234566
-/

namespace SPR.N8.Upper566

open General

/-- A positive witness with these cuts would give a profile in the
initial cube. The closed subdivision rules out every such profile. -/
theorem noDirect {K : Box 8} (W : Witness K)
    (hc : W.chart = .positive) (he : W.cuts = (4, 6)) : False := by
  obtain ⟨A⟩ := profile_of_target W hc he
  exact Bounds566.impossible_of_checked Atlas566.complete A

end SPR.N8.Upper566
