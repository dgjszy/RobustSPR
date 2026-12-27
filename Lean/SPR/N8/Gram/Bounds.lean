import SPR.N8.Gram.Mass

/-!
# Support and degree arithmetic for sums, products and clipping
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise
open Certificate.Radix

/-- Bounds on all exponents, together with exclusion of unused variables. -/
def Fits (n : ℕ) (d : ℕ → ℕ) (p : M) : Prop :=
  ∀ m ∈ p.support, m.support ⊆ Finset.range n ∧ ∀ i, m i ≤ d i

variable {n : ℕ} {d : ℕ → ℕ} {p q : M}

theorem Fits.mono (h : Fits n d p) {u : ℕ → ℕ} (hu : ∀ i, d i ≤ u i) : Fits n u p :=
  fun m hm => ⟨(h m hm).1, fun i => ((h m hm).2 i).trans (hu i)⟩

theorem Fits.subset (h : Fits n d p) (hs : q.support ⊆ p.support) : Fits n d q :=
  fun m hm => h m (hs hm)

theorem Fits.pos (h : Fits n d p) : Fits n d (Gram.pos p) := h.subset (posSupport p)

theorem Fits.add (h : Fits n d p) (k : Fits n d q) : Fits n d (p + q) := by
  intro m hm
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h m) (k m)

theorem Fits.sub (h : Fits n d p) (k : Fits n d q) : Fits n d (p - q) := by
  intro m hm
  exact (Finset.mem_union.mp (MvPolynomial.support_sub ℕ p q hm)).elim (h m) (k m)

theorem Fits.mul (h : Fits n d p) (k : Fits n d q) : Fits n (fun i => 2 * d i) (p * q) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  refine ⟨?_, ?_⟩
  · exact (Finsupp.support_add).trans (Finset.union_subset (h a ha).1 (k b hb).1)
  · intro i
    simp only [Finsupp.add_apply, two_mul]
    exact Nat.add_le_add ((h a ha).2 i) ((k b hb).2 i)

theorem Fits.inj (h : Fits n d p) :
    Set.InjOn (fun m => code d m n) (↑p.support : Set E) := by
  intro a ha b hb he
  exact recover_all (h a ha).2 (h b hb).2 (h a ha).1 (h b hb).1 he

theorem codeBound {m : E} (h : ∀ i, m i ≤ d i) (a : ℕ) : code d m a < count d a := by
  induction a with
  | zero => simp [Certificate.Radix.code, count]
  | succ a ih =>
    rw [Certificate.Radix.code, count]
    have ht := Nat.mul_le_mul_right (d a + 1) (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at ht
    have := h a
    omega

/-- The expansion is needed only in this semantics lemma. -/
theorem ofExpr {e : Lean.Grind.CommRing.Expr} (he : below n e = true)
    (hd : ∀ i, SyntaxBounds.syntaxDegree e i ≤ d i) :
    Fits n d (polyList (expand e)) := by
  intro m hm
  refine ⟨?_, fun i => (SyntaxCertificate.polynomial_degree_bound e hm i).trans (hd i)⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (support_polyList_subset (expand e) hm))
  exact SyntaxBounds.expand_mem_support_subset_range e n (by
    clear ht hm hd
    rw [SyntaxBounds.usesBelow_iff]
    induction e <;> simp_all [below, SyntaxBounds.syntaxVars, or_imp]) ht

end
end SPR.N8.Gram
