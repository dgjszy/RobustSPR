import SPR.General.FixedFactor.Open

/-!
# Strict rational counterexamples repaired by a compact set of factors

Choose the factors in advance. They may form a continuum, and the
numerator is allowed to depend on the chosen factor. A finite list of
rational polynomials suffices. The original box still excludes even a
nonzero weak numerator and has the two rational subbox tests.
-/

namespace SPR.General.FixedFactor

open Polynomial Set WideBoxes Essential

noncomputable section

variable {n q : ℕ} {K : RawBox n} {b : ℝ[X]} {D : Set (RowSpace q)}
  {S : Finset (Fin (n + 1))} {θ : ℝ}

/-- Each factor has a single exact-degree rational coefficient vector
selected from a finite list for the entire original family. -/
def FiniteList (K : RawBox n) (D : Set (RowSpace q)) : Prop :=
  ∃ F : Finset (Coeffs (n + q)), ∀ u ∈ D, ∃ f ∈ F,
    (numeratorPoly (cast f)).natDegree = n + q ∧
    ∀ a, K.Contains a → ∀ w : ℝ,
      0 < ratioRe (numeratorPoly u * a) (numeratorPoly (cast f)) w

/-- A uniform open constraint on both endpoints. -/
def region (D : Set (RowSpace q)) (n : ℕ) : Set (Bounds n) :=
  {p | ∀ u ∈ D, ∃ f : Coeffs (n + q), Good p u (cast f)}

theorem open_region (hc : IsCompact D) (n : ℕ) : IsOpen (region D n) := by
  apply isOpen_universal_compact hc (p := fun y : Bounds n × RowSpace q ↦
    ∃ f : Coeffs (n + q), Good y.1 y.2 (cast f))
  rw [setOf_exists]
  refine isOpen_iUnion fun f ↦ ?_
  exact (open_good n q).preimage
    (show Continuous (fun y : Bounds n × RowSpace q ↦ (y.1, y.2, cast f)) by fun_prop)

theorem finite_of_region (hc : IsCompact D) (hs : K.Stable)
    (hg : ∀ u ∈ D, (numeratorPoly u).natDegree = q ∧ IsHurwitz (numeratorPoly u))
    (hr : (K.lower, K.upper) ∈ region D n) : FiniteList K D := by
  let p := (K.lower, K.upper)
  let U (f : Coeffs (n + q)) := {u : RowSpace q | Good p u (cast f)}
  have ho (f) : IsOpen (U f) := (open_good n q).preimage
    (show Continuous (fun u : RowSpace q ↦ (p, u, cast f)) by fun_prop)
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover U ho (fun u hu ↦ mem_iUnion.mpr (hr u hu))
  refine ⟨F, fun u hu ↦ ?_⟩
  obtain ⟨f, hf, hv⟩ := mem_iUnion₂.mp (hF hu)
  exact ⟨f, hf, Good.exact hv hs (hg u hu).1 (hg u hu).2⟩

theorem uniform (h : ∃ J : RawBox n, (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
    ∃ b, EssentialContacts J b) (hθ : θ < 1) (hq : 0 < q) (hc : IsCompact D)
    (hg : ∀ u ∈ D, (numeratorPoly u).natDegree = q ∧ IsHurwitz (numeratorPoly u)) :
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      (∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) ∧ K.NegativeTests ∧
      Paired K S θ ∧ FiniteList K D := by
  obtain ⟨J, ht, b, H⟩ := h
  have hm : (J.lower, J.upper) ∈ region D n :=
    fun u hu ↦ rational_at H hq (hg u hu).1 (hg u hu).2
  obtain ⟨K, hs, ht, hr, hk, hK, hp⟩ :=
    paired_with (open_region hc n) ⟨J, ht, hm, b, H⟩ hθ
  exact ⟨K, hs, ht, hr, hk, hp, finite_of_region hc hs hg hK⟩

end

end SPR.General.FixedFactor
