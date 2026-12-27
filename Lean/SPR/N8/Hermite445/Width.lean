import SPR.N8.Hermite445.Elementary
import SPR.N8.Middle.Width

/-!
# Nonnegative divided differences of the even width
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial


namespace Jet

variable {a b : ℝ}

def sum (f : ℕ → ℝ → ℝ) (F : ∀ n, Jet a b (f n)) (k : ℕ) :
    Jet a b (fun t => ∑ j ∈ Finset.range k, f j t) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact constant le_rfl
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (F k)

def width (ha : 0 < a) (hab : a < b) {p : ℝ[X]} (h : Middle.Width p) :
    Jet a b (fun t => p.eval t) := by
  simp only [eval_eq_sum_range]
  exact sum (fun n t => p.coeff n * t^n)
    (fun n => (constant (h.coeff n)).mul (power ha hab n)) _

end Jet

end
end SPR.N8.Hermite445
