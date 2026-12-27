import SPR.N8.Upper566.Assemble
import SPR.N8.Upper566.Costs
import SPR.N8.Bounds566.Coverage

/-!
# Applying the interval inequalities to the original nine contacts
-/

namespace SPR.N8.Upper566

open General General.RadiusBound Bounds566

/-- The four corners and both widths are all read before translation.
Only the distances in the projected estimates use the new units. -/
theorem profile_of_target {K : Box 8} (W : Witness K)
    (hc : W.chart = .positive) (he : W.cuts = (4, 6)) :
    Nonempty Projection566.Profile := by
  have ht : test W.chart W.cuts = true := by rw [hc, he, target]
  obtain ⟨R, V⟩ := obtainReading ht
  exact ⟨⟨V.scene, V.transferred, V.head⟩⟩

end SPR.N8.Upper566
