import SPR.N8.Price44.Valid
import SPR.N8.Price44.Table

/-!
# Sharp price contradiction without a preliminary lower cutoff
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

namespace Test

open Certificate.Grid

theorem unitCell {x : ℝ} (h : 0 < x) (k : x < 1) : (⟨0,1,1⟩ : Span).Has x := by
  refine ⟨⟨h.le,?_⟩,⟨h.le,?_⟩⟩ <;> simp [Span.lo,Span.hi,h.le,k.le]

/-- The complete five-dimensional test, including arbitrarily small i. -/
theorem close {A : Model} (h : Inputs A) : False := by
  have hi : In (point A) initial := by
    intro k
    match k with
    | 0 => exact unitCell A.ip A.i1
    | 1 => exact unitCell A.bp A.b1
    | 2 => exact unitCell A.jp A.j1
    | 3 => exact unitCell A.dp A.d1
    | _+4 => exact unitCell A.Hp A.H1
  exact tree _ (fun i j b hb => okFalse ⟨h.toEarlyInputs,hb⟩ h i j) hi

end Test

end
end SPR.N8.Price44
