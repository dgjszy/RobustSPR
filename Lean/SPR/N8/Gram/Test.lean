import SPR.N8.Gram.Quadratic

/-!
# Applying the quadratic test to ring expressions
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise
open Certificate.Radix
open Lean.Grind.CommRing ExprValue SyntaxBounds

def bound (f j k : Expr) (i : ℕ) :=
  max (syntaxDegree f i) (max (syntaxDegree j i) (syntaxDegree k i))

def budget (f j k : Expr) :=
  let u := syntaxMass f
  let v := syntaxMass j
  let w := syntaxMass k
  u + v + w + (4 * (v * w) + u * u)

/-- Read off variable ranges and bit budgets before the packed evaluation. -/
def test (n : ℕ) (f j k : Expr) : Bool :=
  let b := (budget f j k).log2 + 1
  let d := fun i => 2 * bound f j k i
  let x := point d n (b + 1)
  below n f && below n j && below n k && decide (budget f j k < 2 ^ b) &&
    check b (count d n) (value x f) (value x j) (value x k)

theorem massBound (e : Expr) : coefficientMass (polyList (expand e)) ≤ syntaxMass e :=
  (coefficientMass_polyList_le _).trans_eq (termMass_expand e)

/-- Soundness on the entire closed positive orthant. -/
theorem ofTest {n : ℕ} {f j k : Expr} (h : test n f j k = true)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) : Safe (value x f) (value x j) (value x k) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hf, hj⟩, hk⟩, hm⟩, hc⟩ := h
  have h₁ : ∀ i, syntaxDegree f i ≤ bound f j k i := fun _ => le_max_left _ _
  have h₂ : ∀ i, syntaxDegree j i ≤ bound f j k i :=
    fun _ => le_max_of_le_right (le_max_left _ _)
  have h₃ : ∀ i, syntaxDegree k i ≤ bound f j k i :=
    fun _ => le_max_of_le_right (le_max_right _ _)
  simp only [← eval₂_polyList_expand]
  have hd := (massDet (polyList (expand f)) (polyList (expand j)) (polyList (expand k))).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (massBound j) (massBound k)))
      (Nat.mul_le_mul (massBound f) (massBound f)))
  generalize (budget f j k).log2 + 1 = b at hm hc
  simp only [budget] at hm
  apply sound (b := b) (ofExpr hf h₁) (ofExpr hj h₂) (ofExpr hk h₃)
    ((massBound f).trans_lt (by omega)) ((massBound j).trans_lt (by omega))
    ((massBound k).trans_lt (by omega)) (by omega) _ hx
  simpa only [encoded, eval₂_polyList_expand] using hc

end
end SPR.N8.Gram
