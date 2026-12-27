import SPR.N9.Cross.Split

/-!
# An exact binary cover of a nonnegative orthant
-/

namespace SPR.N9.Cross

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue

namespace Split

def Low (i p s : ℕ) (e : Expr) :=
  (changeAt i (.mul (.natCast p) (.var i))
    (.mul (.natCast s) (.add (.natCast 1) (.var i))) e).top

def High (i p s : ℕ) (e : Expr) :=
  (changeAt i (.mul (.natCast p) (.add (.natCast 1) (.var i))) (.natCast s) e).top

def Good (e : Expr) := ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ value x e

theorem dispatch {e : Expr} {i p s : ℕ} (hp : 0 < p) (hs : 0 < s)
    (hl : Good (Low i p s e)) (hh : Good (High i p s e)) : Good e := by
  intro x hx
  have hp' : (0:ℝ) < p := by positivity
  have hs' : (0:ℝ) < s := by positivity
  have go (t : ℝ) (ht : 0 ≤ t) (a b : Expr)
      (hg : Good (changeAt i a b e).top)
      (eq : value (Function.update x i t) a = x i * value (Function.update x i t) b)
      (hb : 0 < value (Function.update x i t) b) : 0 ≤ value x e := by
    have hy (j : ℕ) : 0 ≤ Function.update x i t j := by
      by_cases h : j = i
      · rw [h,Function.update_self]
        exact ht
      · simpa [h] using hx j
    have hz := hg _ hy
    rw [change_spec i a b _ _ eq (fun j hj ↦ Function.update_of_ne hj _ _)] at hz
    exact nonneg_of_mul_nonneg_left hz (pow_pos hb _)
  rcases lt_or_ge ((s:ℝ) * x i) p with h|h
  · have h₁ := sub_pos.mpr h
    have h₂ := div_nonneg (mul_nonneg hs'.le (hx i)) h₁.le
    refine go _ h₂ _ _ hl ?_ ?_
    · simp [value]
      field_simp
      ring
    · simp only [value,Function.update_self,Nat.cast_one]
      exact mul_pos hs' (add_pos_of_pos_of_nonneg one_pos h₂)
  · refine go _ (div_nonneg (sub_nonneg.mpr h) hp'.le) _ _ hh ?_ ?_
    · simp only [value,Nat.cast_one,Function.update_self]
      field_simp
      ring
    · exact hs'

/-- Each internal node is a split at p/s in the i-th current coordinate. -/
inductive Tree where
  | ok
  | cut (i p s : ℕ) (l r : Tree)

def check (n : ℕ) : Tree → Expr → Bool
  | .ok,e => Radix.check n e
  | .cut i p s l r,e =>
    decide (0 < p) && decide (0 < s) && check n l (Low i p s e) && check n r (High i p s e)

theorem sound {n : ℕ} {e : Expr} {t : Tree} (h : check n t e = true) : Good e := by
  induction t generalizing e with
  | ok => exact Radix.sound h
  | cut i p s l r hl hr =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact dispatch h.1.1.1 h.1.1.2 (hl h.1.2) (hr h.2)

end Split
end
end SPR.N9.Cross

