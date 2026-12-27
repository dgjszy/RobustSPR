import SPR.N8.Horizontal.Windows
import SPR.N8.Horizontal.Charges
import SPR.N8.Horizontal.Fees
import SPR.N8.Horizontal.Close

/-!
# Contradiction for the two windows on the same physical spectra
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)


/-- The lower even endpoint cannot be negative at both inner weak roots. -/
theorem impossible (h₁ : P.f * upper P.toLayout P.s < P.E.eval P.s)
    (h₂ : P.f * upper P.toLayout P.h < P.E.eval P.h) : False := by
  obtain ⟨F,he⟩ := project P.toLayout
  obtain ⟨C,hc⟩ := mapped (P := P) he
  exact Test.close ⟨F,C.N,C.np,C.nh,hc.product,hc.contact,he.fee P.bound,
    he.fee' P.outer_lower,hc.early,hc.middle,hc.window₁ h₁,hc.window₀ h₂⟩

end Data

end
end SPR.N8.Horizontal
