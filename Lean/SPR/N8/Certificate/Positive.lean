import SPR.N8.Certificate.Radix

/-!
# A mixed-radix coefficient test in any number of variables

The test bounds all exponents and the total coefficient mass directly
from syntax. A single mask checks the sign of every packed digit.
-/

namespace SPR.N8.Certificate.Radix

open Lean.Grind.CommRing SPR.N6.Tail
open TermEncoding ExprValue SyntaxBounds SyntaxCertificate

def below (n : ℕ) : Expr → Bool
  | .var i => decide (i < n)
  | .neg e | .pow e _ => below n e
  | .add e f | .sub e f | .mul e f => below n e && below n f
  | _ => true

private theorem spec {e : Expr} {n : ℕ} (h : below n e = true) : usesBelow e n := by
  rw [usesBelow_iff]
  induction e <;> simp_all [below,syntaxVars,or_imp]

private theorem support {e : Expr} {n : ℕ} (h : below n e = true) {m : E}
    (hm : m ∈ (polyList (expand e)).support) : m.support ⊆ Finset.range n := by
  classical
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (support_polyList_subset (expand e) hm))
  exact expand_mem_support_subset_range e n (spec h) ht

def check (n : ℕ) (e : Expr) : Bool :=
  let m := syntaxMass e
  let b := m.log2+2
  let d := syntaxDegree e
  below n e && decide (1 < 2 ^ b) && decide (m + (2 ^ (b - 1) - 1) < 2 ^ b) &&
    DigitSign.unsignedSlots b (count d n) (value (point d n b) e)

/-- Evaluate the certified polynomial at arbitrary nonnegative real arguments. -/
theorem sound {n : ℕ} {e : Expr} (h : check n e = true)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ value x e := by
  classical
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb⟩,hm⟩,ht⟩ := h
  let p := polyList (expand e)
  rw [← eval₂_polyList_expand,MvPolynomial.eval₂_eq]
  apply Finset.sum_nonneg
  intro m hmem
  apply mul_nonneg _ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)
  change 0 ≤ ((p.coeff m : ℤ) : ℝ)
  suffices 0 ≤ p.coeff m by exact_mod_cast this
  apply DigitSign.supported_coefficients e _ _
    (fun t ↦ code (syntaxDegree e) t n) _ hb hm ht _ _ m hmem
  · exact fun t ht ↦ point_eq _ _ _ _ (support hf ht)
  · intro t ht u hu
    exact recover_all (polynomial_degree_bound e ht) (polynomial_degree_bound e hu)
      (support hf ht) (support hf hu)

end SPR.N8.Certificate.Radix
