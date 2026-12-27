import SPR.N8.Bounds445.Range
import SPR.N8.Bounds445.Chord
import SPR.N8.Bounds445.Project
import SPR.N8.Bounds445.ThirdPass
import SPR.N8.Bounds445.Times
import SPR.N8.Bounds445.AllSamples
import SPR.N8.Bounds445.Payments

/-!
# Preservation of the profile under subdivision and price tests
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445


/-- The extra natural lower bound is preserved by every split.
The strict upper bound on w needed in the price pass is restored by order. -/
def Member (P : Profile) (b : Cell) := Fits P b ∧ 0 < b.i

variable {P : Profile} {b : Cell}

theorem Fits.pass (h : Fits P b) (V : Conditions P) : Fits P b.pass :=
  (((h.order.ratios.times.first.third.chord V).project V).terminal V)

theorem Member.step (V : Conditions P) (h : Member P b) : Member P b.step :=
  let hr := Range.pass h.2
  ((h.1.pass V).windows V).prices V hr.i hr.w

theorem Member.cut (h : Member P b) (j : ℕ) :
    Member P (b.left j) ∨ Member P (b.right j) := by
  rcases h.1.split j with he | he
  · exact Or.inl ⟨he,Range.left h.2 j⟩
  · exact Or.inr ⟨he,Range.right h.1 h.2 j⟩

/-- Every actual solution would survive each pass, and belong
to at least one child of every bisection it meets. -/
theorem invariant (V : Conditions P) : Invariant (Member P) where
  alive h := h.1.alive
  step := Member.step V
  cut h := h.cut

/-- Zero projection is covered in either sign. The conclusion only
uses the two complete trees and real conditions established from the reading. -/
theorem impossible_of_checked (hpos : Checked (initial true)) (hneg : Checked (initial false))
    (V : Conditions P) : False := by
  have hi (a : Bool) : 0 < (initial a).i := by
    change 0 < unit/1000
    decide
  rcases le_total 0 P.U with he|he
  · exact hpos (Member P) (invariant V) ⟨Fits.initialFit V true he, hi true⟩
  · exact hneg (Member P) (invariant V) ⟨Fits.initialFit V false he, hi false⟩

end
end SPR.N8.Bounds445
