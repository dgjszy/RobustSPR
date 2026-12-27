import SPR.N6.Algebra.Tail.UpperRatio.DigitSign

/-!
# Strict positivity of the first-band control coefficients

The six variables are the ordered positive gaps `d,e,f,g,h` and the first root
`a`. Give each supported monomial its own base digit, then test the signs of
all coefficients at once. A second evaluation at ones proves nonemptiness.
-/
namespace SPR.N6.FirstBand.GapPolynomial
open Tail Tail.TermEncoding Tail.ExprValue Tail.SyntaxBounds Lean.Grind.CommRing

/-- Strides for the exponents of (d,e,f,g,h,a), with the cubic in a innermost. -/
private def stride : ℕ → ℕ
  | 0 => 131072 | 1 => 8192 | 2 => 512 | 3 => 32 | 4 => 4 | 5 => 1 | _ => 0

private def key (m : E) : ℕ :=
  ((((m 0 * 16 + m 1) * 16 + m 2) * 16 + m 3) * 8 + m 4) * 4 + m 5

private def point (i : ℕ) : ℤ := ((1 : ℕ) <<< (48 * stride i))

private def fits (q : Expr) : Prop :=
  usesBelow q 6 ∧ syntaxDegree q 1 < 16 ∧ syntaxDegree q 2 < 16 ∧
    syntaxDegree q 3 < 16 ∧ syntaxDegree q 4 < 8 ∧ syntaxDegree q 5 < 4

private instance (q : Expr) : Decidable (fits q) := by
  unfold fits usesBelow
  infer_instance

private lemma support_bounds {q : Expr} (hf : fits q) {m : E}
    (hm : m ∈ (polyList (expand q)).support) :
    m.support ⊆ Finset.range 6 ∧ m 1 < 16 ∧ m 2 < 16 ∧ m 3 < 16 ∧ m 4 < 8 ∧ m 5 < 4 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp <|
    List.mem_toFinset.mp (support_polyList_subset (expand q) hm)
  exact ⟨expand_mem_support_subset_range q 6 hf.1 ht,
    (expand_mem_degree q ht 1).trans_lt hf.2.1, (expand_mem_degree q ht 2).trans_lt hf.2.2.1,
    (expand_mem_degree q ht 3).trans_lt hf.2.2.2.1,
    (expand_mem_degree q ht 4).trans_lt hf.2.2.2.2.1,
    (expand_mem_degree q ht 5).trans_lt hf.2.2.2.2.2⟩

private lemma realizes (m : E) (hm : m.support ⊆ Finset.range 6) :
    m.prod (fun i n => point i ^ n) = ((2 ^ 48 : ℕ) : ℤ) ^ key m := by
  rw [Finsupp.prod_of_support_subset m hm _ (by simp)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, point, stride, Nat.shiftLeft_eq,
    one_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
  congr 1
  unfold key
  ring

private lemma separates {q : Expr} (hf : fits q) :
    Set.InjOn key (↑(polyList (expand q)).support : Set E) := by
  intro n hn m hm heq
  obtain ⟨hs,a,b,c,d,e⟩ := support_bounds hf hn
  obtain ⟨hs',a',b',c',d',e'⟩ := support_bounds hf hm
  ext i
  by_cases hi : i < 6
  · unfold key at heq
    interval_cases i <;> omega
  · have h₁ : i ∉ n.support := fun h => hi (Finset.mem_range.mp (hs h))
    have h₂ : i ∉ m.support := fun h => hi (Finset.mem_range.mp (hs' h))
    rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]

private def context (d e f g h a : ℝ) : Context ℝ :=
  .branch 3 (.branch 2 (.branch 1 (.leaf d) (.leaf e)) (.leaf f))
    (.branch 5 (.branch 4 (.leaf g) (.leaf h)) (.leaf a))

/-- The closed computations certify every assignment of the six positive parameters. -/
theorem positive (q : Expr) (d e f g h a : ℝ)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (ha : 0 < a)
    (hfit : fits q) (hmass : syntaxMass q + (2^(48-1)-1) < 2^48)
    (hsign : DigitSign.unsignedSlots 48 (16 * 131072) (value point q) = true)
    (hnonzero : 0 < value (fun _ => (1 : ℤ)) q) : 0 < q.denote (context d e f g h a) := by
  classical
  let p := polyList (expand q)
  rw [← value_eq_denote]
  have hv (i : ℕ) : 0 < Var.denote (context d e f g h a) i := by
    simp only [Var.denote, context, Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
    split <;> split <;> first | assumption | split <;> assumption
  have hc := DigitSign.supported_coefficients q 48 _ key point (by decide) hmass hsign
    (fun m hm => realizes m (support_bounds hfit hm).1) (separates hfit)
  have hsupport : p.support.Nonempty := by
    by_contra hempty
    have hz : p = 0 := by simpa using Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [← eval₂_polyList_expand] at hnonzero
    change 0 < MvPolynomial.eval₂ _ _ p at hnonzero
    simp [hz] at hnonzero
  rw [← eval₂_polyList_expand, MvPolynomial.eval₂_eq]
  apply Finset.sum_pos _ hsupport
  intro m hm
  have hcoeff := lt_of_le_of_ne (hc m hm) (Ne.symm (MvPolynomial.mem_support_iff.mp hm))
  exact mul_pos (by change 0 < ((p.coeff m : ℤ) : ℝ); exact_mod_cast hcoeff)
    (Finset.prod_pos (fun i _ => pow_pos (hv i) _))

end SPR.N6.FirstBand.GapPolynomial
