import SPR.N9.FreeEndgame.Iterate
import SPR.N9.FreeCalc.Cover
import SPR.N9.SingleLate.Close
import SPR.N9.FreePin.Extract

/-!
# Exclusion of the last two physical endpoint orientations
-/

noncomputable section
namespace SPR.N9.FreeEndgame

open FreeCalc

/-- With the actual common chart as witness, follow the split tree from its root. -/
theorem exclude (C : FreePin.Layout) : False :=
  obstruct covered (FreeBounds.origin ⟨C⟩)

/-- The two orientations use their own physical extractions. -/
theorem impossible {d : Pattern} (hd : FinalFive.atFree d)
    (hw : SPR.N9.Limit.Physical d) : False := by
  obtain ⟨K,g,⟨R⟩⟩ := hw
  rcases hd with h|h
  · obtain ⟨C⟩ := FreePin.direct_chart R h
    exact exclude C
  obtain ⟨C⟩ := FreePin.reciprocal_chart R h
  exact exclude C

/-- Neither of the last two endpoint charts can occur at first loss. -/
theorem no_actual : ¬ FinalFive.Actual FinalFive.atFree := by
  rintro ⟨K,g,d,_,hd,hr⟩
  exact impossible hd ⟨K,g,hr⟩


end SPR.N9.FreeEndgame
end
