import SPR.General.Pole.Obstruction
import Mathlib.Analysis.Convex.Topology

/-!
# Same number of independent intervals after a slow extension

The simplex of nonnegative coefficient vectors of total mass one is compact.
Strict negativity of at least one actual row for each vector therefore
survives a single sufficiently small choice of the new fixed constant.
-/

namespace SPR.General.Pole

open Polynomial Set
open scoped Topology

variable {n : ℕ}

theorem evaluation_continuous (z : ℂ) :
    Continuous (fun x : RowSpace n ↦ Segment.value (numeratorPoly x) z) := by
  simp only [Segment.value, numeratorPoly, WideBoxes.polynomial, eval₂_finsetSum, eval₂_mul,
    eval₂_C, eval₂_pow, eval₂_X, Complex.coe_algebraMap]
  fun_prop

theorem polynomial_nonneg {x : RowSpace n} (hx : x ∈ stdSimplex ℝ (Fin (n + 1)))
    (j : ℕ) : 0 ≤ (numeratorPoly x).coeff j := by
  by_cases h : j < n + 1
  · exact (coeff_numeratorPoly x ⟨j, h⟩).symm ▸ hx.1 ⟨j, h⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_numeratorPoly_le x).trans_lt (by omega))]

theorem polynomial_ne {x : RowSpace n} (hx : x ∈ stdSimplex ℝ (Fin (n + 1))) :
    numeratorPoly x ≠ 0 := by
  intro h
  have hz (i : Fin (n + 1)) : x i = 0 := by rw [← coeff_numeratorPoly x i, h, coeff_zero]
  have := hx.2
  simp [hz] at this

theorem compact_vectors {g : ℝ[X]} (hne : g ≠ 0) (hd : g.natDegree ≤ n)
    (hp : ∀ j, 0 ≤ g.coeff j) :
    ∃ x ∈ stdSimplex ℝ (Fin (n + 1)), ∃ c : ℝ, 0 < c ∧ numeratorPoly x = C c * g := by
  let u := ∑ j : Fin (n + 1), g.coeff j
  have hu : 0 < u := by
    apply Finset.sum_pos' (fun i _ ↦ hp _)
    refine ⟨⟨g.natDegree, Nat.lt_succ_of_le hd⟩, Finset.mem_univ _, ?_⟩
    exact lt_of_le_of_ne (hp g.natDegree) (leadingCoeff_ne_zero.mpr hne).symm
  let x : RowSpace n := fun i ↦ u⁻¹ * g.coeff i
  have hx : x ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun i ↦ mul_nonneg (inv_pos.mpr hu).le (hp _), ?_⟩
    unfold x
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hu.ne'
  refine ⟨x, hx, u⁻¹, inv_pos.mpr hu, ?_⟩
  have hdeg : (C u⁻¹ * g).natDegree ≤ n := by
    rw [natDegree_C_mul (inv_ne_zero hu.ne')]
    exact hd
  simpa only [coeff_C_mul] using numeratorPoly_eq_of_degree hdeg

/-- A witness may depend on the numerator and the perturbation. -/
private def Witness (K : Box n) (z : ℝ × RowSpace (n + 2)) : Prop :=
  ∃ a, K.Contains a ∧ ∃ w : ℝ,
    Segment.pairing (X * (X * a + C z.1)) (numeratorPoly z.2) w < 0

private theorem witness_open (K : Box n) : IsOpen {z | Witness K z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨a, ha, w, hw⟩
  let f := fun y : ℝ × RowSpace (n + 2) ↦
    Segment.pairing (X * (X * a + C y.1)) (numeratorPoly y.2) w
  have hc : Continuous f := by
    have hnum := (evaluation_continuous (n := n + 2) (Complex.I * (w : ℂ))).comp
      (continuous_snd (X := ℝ))
    have hden : Continuous (fun y : ℝ × RowSpace (n + 2) ↦
        Segment.value (X * (X * a + C y.1)) (Complex.I * (w : ℂ))) := by
      simp only [Segment.value, eval₂_mul, eval₂_X, eval₂_add, eval₂_C, Complex.coe_algebraMap]
      fun_prop
    exact Complex.continuous_re.comp (hnum.mul hden.star)
  refine Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
    (show f z < 0 from hw)) ?_
  exact fun _ hy ↦ ⟨a, ha, w, hy⟩

private theorem of_witnesses {K : Box n} {δ : ℝ}
    (h : ∀ x ∈ stdSimplex ℝ (Fin (n + 2 + 1)), Witness K (δ, x)) :
    (K.slow δ).BlocksPole := by
  intro g hne hd hp
  obtain ⟨x, hx, c, hc, heq⟩ := compact_vectors (n := n + 2) hne hd hp
  obtain ⟨a, ha, w, hw⟩ := h x hx
  refine ⟨_, K.contains_slow ha δ, w, ?_⟩
  have hmul (p : ℝ[X]) : Segment.pairing p (C c * g) w = c * Segment.pairing p g w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  change Segment.pairing (X * (X * a + C δ)) (numeratorPoly x) w < 0 at hw
  rw [heq, hmul] at hw
  exact neg_of_mul_neg_right hw hc.le

/-- The entire certificate persists as the constant increases from zero. -/
theorem next {K : Box n} (hs : K.Stable) (hk : K.BlocksPole) :
    ∃ δ > (0 : ℝ), (K.slow δ).Stable ∧ (K.slow δ).BlocksPole := by
  obtain ⟨ε, hε, hstable⟩ := K.stable_slow hs
  have hop := isOpen_universal_compact (p := Witness K)
    (isCompact_stdSimplex ℝ (Fin (n + 2 + 1))) (witness_open K)
  have hmem : ∀ x ∈ stdSimplex ℝ (Fin (n + 2 + 1)), Witness K (0, x) := by
    intro x hx
    simpa only [Witness, map_zero, add_zero] using
      blocks_at_zero hs hk (polynomial_ne hx) (natDegree_numeratorPoly_le x)
        (polynomial_nonneg hx)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop 0 hmem
  let δ := min ε r / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hl : δ < min ε r := half_lt_self (lt_min hε hr)
  refine ⟨δ, hd, hstable δ ⟨hd, hl.trans_le (min_le_left _ _)⟩, of_witnesses (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
  exact hl.trans_le (min_le_right _ _)

end SPR.General.Pole
