import SPR.N9.Minor.Ledger

/-!
# Nonnegative witnesses can be added before the sign test
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def portion (a w : ℕ → ℝ) :=
  (a 0 * w 0 + a 1 * w 1 + a 2 * w 2) * L.up a +
  (a 0 * w 3 + a 1 * w 4 + a 2 * w 5) * L.lift a +
  w 6 * (3 * a 3 * (L.K a - sum₅ a) + 2 * a 2 * L.K a) +
  w 7 * (4 * a 4 * (L.K a - sum₅ a) + a 3 * L.K a)+
  w 8 * ((L.y - L.z) ^ 2 * a 0 - a 2) ^ 2

theorem portion_eq (a w : ℕ → ℝ) :
    quad a (fun i j ↦ row i j L.x L.y L.z L.e w) = L.portion a w := by
  rw [portion,← L.fees,← L.extras]
  norm_num [quad,row,sqRate,K,sum₅,sum_range_succ,N]
  ring

theorem paid {a : ℕ → ℝ} (H : L.Allowed a) (g : Advice) :
    0 ≤ quad a (fun i j ↦ row i j L.x L.y L.z L.e (L.take g)) := by
  rw [L.portion_eq]
  have h₀ := H.nn 0 (by decide)
  have h₁ := H.nn 1 (by decide)
  have h₂ := H.nn 2 (by decide)
  have h (i : ℕ) := L.valid g i
  unfold portion
  apply add_nonneg _ (mul_nonneg (h _) (sq_nonneg _))
  apply add_nonneg _ (mul_nonneg (h _) H.D)
  apply add_nonneg _ (mul_nonneg (h _) H.C)
  apply add_nonneg
  · exact mul_nonneg (add_nonneg (add_nonneg (mul_nonneg h₀ (h _))
      (mul_nonneg h₁ (h _))) (mul_nonneg h₂ (h _))) H.A
  · exact mul_nonneg (add_nonneg (add_nonneg (mul_nonneg h₀ (h _))
      (mul_nonneg h₁ (h _))) (mul_nonneg h₂ (h _))) H.B

end Site

end
end SPR.N9.Minor

