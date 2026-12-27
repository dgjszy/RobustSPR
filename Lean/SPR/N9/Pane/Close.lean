import SPR.N9.Pane.Sound
import SPR.N9.Pane.Cover
import SPR.N9.SixBox.Close

/-!
# Both orientations of the single-end chart with remote contacts
-/
namespace SPR.N9.Pane
noncomputable section

open Normal SPR.General Polynomial

/-- Neither shifted chart can occur in a counterexample. -/
theorem reject {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : (Pole44.direct d || Pole44.reciprocal d) = true) : False := by
  obtain ⟨G,σ,A⟩ := Pole44.necessary R h
  exact refute Cell.cover A

def sector : Exclusion where
  test d := Pole44.direct d || Pole44.reciprocal d
  reject := by
    intro K b d R h
    exact reject R h

def exclusion : Exclusion := SixBox.exclusion.merge sector

set_option maxHeartbeats 26000000 in
-- Re-evaluate all earlier tests, including the unshifted negative chart.
/-- Two more charts are discharged on the original finite list. -/
theorem count : exclusion.remaining.length = 23 := by
  decide +kernel

end
end SPR.N9.Pane
