import SPR.N8.Five.Pattern
import SPR.N8.Stack.Catalogue

/-!
# Reading the ordered five contacts in either orientation
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open General View

/-- Read the actual cells, including the first row and both last rows. -/
def test (k : PhaseChart) (c : ℕ × ℕ) (o b : Bool) : Bool :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 o b (i 0) (i 1) (i 3) (i 4) (i 5) (i 6) (i 7) (i 8))

theorem index :
    Stack.positive.filter (fun c => test .positive c false false) = [(2,8),(3,8)] ∧
    Stack.positive.filter (fun c => test .positive c false true) = [(2,7),(3,7)] ∧
    Stack.negative.filter (fun c => test .negative c true false) = [(1,7)] ∧
    Stack.negative.filter (fun c => test .negative c true true) = [(2,7)] := by decide +kernel

end
end SPR.N8.Five
