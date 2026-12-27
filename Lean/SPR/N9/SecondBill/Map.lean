import SPR.N9.SecondBill.Profile

/-!
# Evaluation through the common formula
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

namespace Pack

variable (X : ℕ → ℝ)

theorem map (high lower : Bool) (h D i t R j d g b A B : Pack) :
    eval X (basis high lower h D i t R j d g b A B) =
      basis high lower (eval X h) (eval X D) (eval X i) (eval X t)
        (eval X R) (eval X j) (eval X d) (eval X g) (eval X b) (eval X A) (eval X B) := by
  cases high <;> cases lower <;>
    simp only [basis,Bool.false_eq_true,if_true,if_false,diff,product,power,numeric,sum]

theorem var (n : ℕ) : eval X (raw (.var n)) = X n := by
  change Weight.factor X ⟨0,0,0,0⟩ * X n = _
  simp [Weight.factor]

theorem off : eval X offset = 1 + X 0 := by
  change Weight.factor X ⟨1,0,0,0⟩ * ↑(1 : ℕ) = _
  simp [Weight.factor]

theorem rad : eval X radial = 1 + X 1 := by
  change Weight.factor X ⟨0,1,0,0⟩ * ↑(1 : ℕ) = _
  simp [Weight.factor]

theorem mag : eval X scale = X 2 + X 3 + 1 := by
  change Weight.factor X ⟨0,0,1,0⟩ * ↑(1 : ℕ) = _
  simp [Weight.factor]

theorem extra : eval X excess = 1 + X 4 := by
  change Weight.factor X ⟨0,0,0,1⟩ * ↑(1 : ℕ) = _
  simp [Weight.factor]

end Pack

end
end SPR.N9.SecondBill
