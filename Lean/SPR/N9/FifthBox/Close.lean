import SPR.N9.FifthBox.Sound
import SPR.N9.FifthBox.Pass

/-!
# The three-coordinate scalar obstruction
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

/-- No positive triple and nonnegative degree deficit meet the joint test. -/
theorem impossible (w : p.Valid) : False := by
  have h := p.initial.live w 22
  rw [pass] at h
  contradiction

end Point

end
end SPR.N9.FifthBox
