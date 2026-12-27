import SPR.N9.Plane.Cubic
import SPR.N9.Plane.Slopes
import SPR.N9.Plane.Reduce

/-!
# Common scale tests with both fourth endpoints
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

namespace Tests
variable {P} (g : P.Tests)
include g

/-- This endpoint choice works together with every permitted pair of slopes. -/
theorem joint :
    (P.affordable P.factor3 0 ∨ P.affordable P.factor3 (P.b * P.t)) ∧
    (∀ m, P.Range m → P.falls (P.u₁ m) ∧ P.falls (P.u₂ m)) ∧ P.n * P.U₀ < 1 :=
  ⟨g.ends P.bound3 (P.ra.trans g.a_lt).le,fun _ h => ⟨g.slope₁ h,g.slope₂ h⟩,g.budget⟩
end Tests
end Data

end
end SPR.N9.Plane
