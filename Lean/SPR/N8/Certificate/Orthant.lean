import SPR.N6.Algebra.Tail.UpperRatio.DigitSign

/-!
# Four-variable orthant certificates

Use the general coefficient lemma from the sixth-order library with
mixed radices determined by the degree bounds. The choice of bit width
is checked separately, so a poor choice only makes the test fail.
-/

namespace SPR.N8.Certificate

open Lean.Grind.CommRing SPR.N6.Tail
open TermEncoding ExprValue SyntaxBounds SyntaxCertificate

/-- Does the syntax mention only the four designated variables? -/
def four : Expr → Bool
  | .var i => decide (i < 4)
  | .neg e | .pow e _ => four e
  | .add e f | .sub e f | .mul e f => four e && four f
  | _ => true

theorem four_spec (e : Expr) (h : four e = true) : usesBelow e 4 := by
  rw [usesBelow_iff]
  induction e <;> simp_all [four,syntaxVars,or_imp]

/-- Each coordinate is a power of the packing base. -/
def point (b d₁ d₂ d₃ : ℕ) (i : ℕ) : ℤ :=
  ((1 : ℕ) <<< (b * match i with
    | 0 => (d₁ + 1) * (d₂ + 1) * (d₃ + 1)
    | 1 => (d₂ + 1) * (d₃ + 1)
    | 2 => d₃ + 1
    | 3 => 1
    | _ => 0))

theorem point_spec (b d₁ d₂ d₃ : ℕ) :
    point b d₁ d₂ d₃ = Encoding4.vars (2 ^ b) d₁ d₂ d₃ := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 =>
    simp [point,Encoding4.vars,Nat.shiftLeft_eq,pow_mul]

/-- Check the syntax, digit size and all coefficient signs. -/
def orthant (e : Expr) : Bool :=
  let m := syntaxMass e
  let b := m.log2+2
  let d₁ := syntaxDegree e 1
  let d₂ := syntaxDegree e 2
  let d₃ := syntaxDegree e 3
  let n := (syntaxDegree e 0+1)*(d₁+1)*(d₂+1)*(d₃+1)
  four e && decide (1 < 2 ^ b) && decide (m + (2 ^ (b - 1) - 1) < 2 ^ b) &&
    DigitSign.unsignedSlots b n (value (point b d₁ d₂ d₃) e)

/-- A checked expression is nonnegative on the closed positive orthant. -/
theorem orthant_spec {e : Expr} (h : orthant e = true)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ value x e := by
  classical
  simp only [orthant,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb⟩,hm⟩,ht⟩ := h
  have hv := four_spec _ hf
  let p := polyList (expand e)
  rw [← eval₂_polyList_expand,MvPolynomial.eval₂_eq]
  apply Finset.sum_nonneg
  intro m hmem
  apply mul_nonneg _ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)
  change 0 ≤ ((p.coeff m : ℤ) : ℝ)
  suffices 0 ≤ p.coeff m by exact_mod_cast this
  apply DigitSign.supported_coefficients e _ _
    (Encoding4.code (syntaxDegree e 1) (syntaxDegree e 2) (syntaxDegree e 3)) _
    hb hm ht _ _ m hmem
  · intro v h
    rw [point_spec]
    exact Encoding4.vars_power_code _ _ _ _ _ (polynomial_support_four e hv h)
  · intro v h₁ w h₂
    exact Encoding4.code_injective _ _ _
      (polynomial_degree_bound e h₁ 1) (polynomial_degree_bound e h₁ 2)
      (polynomial_degree_bound e h₁ 3) (polynomial_degree_bound e h₂ 1)
      (polynomial_degree_bound e h₂ 2) (polynomial_degree_bound e h₂ 3)
      (polynomial_support_four e hv h₁) (polynomial_support_four e hv h₂)

end SPR.N8.Certificate
