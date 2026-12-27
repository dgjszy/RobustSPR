import SPR.N6.Algebra.Tail.UpperRatio.SignTests

/-! All sixteen closed sign checks. Kernel reduction evaluates the small
arithmetic formulas at integer powers of two. DigitSign.orthant proves
that each successful check entails nonnegativity on the whole orthant. -/
namespace SPR.N6.Tail.UpperRatio
open DigitSign ExprValue SyntaxBounds

private abbrev expression (low leftLarge : Bool) (i : Entry) :=
  testExpr low leftLarge i (multiplier low leftLarge i)

set_option Elab.async false
set_option maxRecDepth 16384

private def Valid (low leftLarge : Bool) (i : Entry) : Prop :=
  let a := packedVars 80
  let m := if multiplier low leftLarge i then (2 + a 0 * a 1)^6 else 1
  unsigned 80 (m * chart low leftLarge i (a 0) (a 1) (a 2) (a 3) (a 4)) = true

-- Each reduction is checked separately so that its large integers can be released.
private theorem highRightConstant : Valid false false .constant := by
  unfold Valid
  decide +kernel

private theorem highRightSquare : Valid false false .square := by
  unfold Valid
  decide +kernel

private theorem highRightBefore : Valid false false .before := by
  unfold Valid
  decide +kernel

private theorem highRightContact : Valid false false .contact := by
  unfold Valid
  decide +kernel

private theorem highRightAfter : Valid false false .after := by
  unfold Valid
  decide +kernel

private theorem highLeftConstant : Valid false true .constant := by
  unfold Valid
  decide +kernel

private theorem highLeftLinear : Valid false true .linear := by
  unfold Valid
  decide +kernel

private theorem highLeftSquare : Valid false true .square := by
  unfold Valid
  decide +kernel

private theorem lowRightConstant : Valid true false .constant := by
  unfold Valid
  decide +kernel

private theorem lowRightLinear : Valid true false .linear := by
  unfold Valid
  decide +kernel

private theorem lowRightSquare : Valid true false .square := by
  unfold Valid
  decide +kernel

private theorem lowLeftConstant : Valid true true .constant := by
  unfold Valid
  decide +kernel

private theorem lowLeftSquare : Valid true true .square := by
  unfold Valid
  decide +kernel

private theorem lowLeftBefore : Valid true true .before := by
  unfold Valid
  decide +kernel

private theorem lowLeftContact : Valid true true .contact := by
  unfold Valid
  decide +kernel

private theorem lowLeftAfter : Valid true true .after := by
  unfold Valid
  decide +kernel

private theorem check (low leftLarge : Bool) (i : Entry) (h : needed low leftLarge i) :
    syntaxMass (expression low leftLarge i) + (2^(80-1)-1) < 2^80 ∧
    fits (expression low leftLarge i) ∧ Valid low leftLarge i := by
  constructor
  · cases low <;> cases leftLarge <;> cases i <;> decide
  constructor
  · unfold fits usesBelow
    cases low <;> cases leftLarge <;> cases i <;> decide
  · match low, leftLarge, i with
    | false, false, .constant => exact highRightConstant
    | false, false, .square => exact highRightSquare
    | false, false, .before => exact highRightBefore
    | false, false, .contact => exact highRightContact
    | false, false, .after => exact highRightAfter
    | false, false, .linear => contradiction
    | false, true, .constant => exact highLeftConstant
    | false, true, .linear => exact highLeftLinear
    | false, true, .square => exact highLeftSquare
    | false, true, .before => contradiction
    | false, true, .contact => contradiction
    | false, true, .after => contradiction
    | true, false, .constant => exact lowRightConstant
    | true, false, .linear => exact lowRightLinear
    | true, false, .square => exact lowRightSquare
    | true, false, .before => contradiction
    | true, false, .contact => contradiction
    | true, false, .after => contradiction
    | true, true, .constant => exact lowLeftConstant
    | true, true, .square => exact lowLeftSquare
    | true, true, .before => exact lowLeftBefore
    | true, true, .contact => exact lowLeftContact
    | true, true, .after => exact lowLeftAfter
    | true, true, .linear => contradiction


private def assignment (A k f y z : ℝ) : ℕ → ℝ
  | 0 => A | 1 => k | 2 => f | 3 => y | 4 => z | _ => 0

/-- The sign test for the actual real parameters, after cancelling the multiplier. -/
theorem chart_nonnegative (low leftLarge : Bool) (i : Entry) (h : needed low leftLarge i)
    {A k f y z : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hf : 0 ≤ f)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ chart low leftLarge i A k f y z := by
  obtain ⟨hm,hd,hc⟩ := check low leftLarge i h
  have hv (j : ℕ) : 0 ≤ assignment A k f y z j := by
    match j with
    | 0 => exact hA | 1 => exact hk | 2 => exact hf | 3 => exact hy | 4 => exact hz
    | _+5 => exact le_rfl
  have htest : unsigned 80 (value (packedVars 80) (expression low leftLarge i)) = true := by
    rw [interpret_test]
    exact hc
  have hh := orthant _ 80 (by decide) hm hd htest _ hv
  rw [interpret_test] at hh
  change 0 ≤ (if multiplier low leftLarge i then (2+A*k)^6 else 1) *
    chart low leftLarge i A k f y z at hh
  have hp : 0 < (if multiplier low leftLarge i then (2+A*k)^6 else 1 : ℝ) := by
    split <;> positivity
  exact (mul_nonneg_iff_of_pos_left hp).mp hh

end SPR.N6.Tail.UpperRatio
