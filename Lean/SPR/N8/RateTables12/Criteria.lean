import SPR.N8.RateTables12.Formula

/-!
# Checking the two outer powers and four packed exponents
-/

namespace SPR.N8.RateTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


open Series

/-- Nonnegative Horner lists at both outer variables. -/
theorem slice_nonneg {x : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {l : Seq} (h : ∀ e ∈ l, 0 ≤ value x e) : 0 ≤ read x u l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (h a (by simp)) (mul_nonneg hu (ih (fun e he => h e (by simp [he]))))

def check4 (e : Expr) : Bool := (slices 4 e).all orthant

def check5 (e : Expr) : Bool := (slices 5 e).all check4

theorem check5_spec {e : Expr} (h : check5 e = true)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ value x e := by
  simp only [check5, check4, List.all_eq_true] at h
  rw [← slices_spec x 5]
  apply slice_nonneg (hx 5)
  intro a ha
  rw [← slices_spec x 4]
  exact slice_nonneg (hx 4) (fun b hb => orthant_spec (h a ha b hb) x hx)

end
end SPR.N8.RateTables12
