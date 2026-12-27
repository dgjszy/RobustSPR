import SPR.General.Pole.FastStability
import SPR.General.Pole.Propagation

/-!
# An obstruction with one extra term at each end

For a box of order n, test nonnegative polynomials of degree at most n+2
against the shifted source s*a. These tests allow a Laurent term 1/s and
a polynomial part of degree one in the transfer ratio. At the singular
limit of a fast extension the extra leading coordinate is forced to zero.
-/

namespace SPR.General

open Polynomial Set

variable {n : ℕ}

/-- The two-ended obstruction, using only actual sources and finite real frequencies. -/
def Box.BlocksEnds (K : Box n) : Prop :=
  ∀ g : ℝ[X], g ≠ 0 → g.natDegree ≤ n + 2 → (∀ j, 0 ≤ g.coeff j) →
    ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing (X * a) g w < 0

theorem Box.BlocksEnds.pole {K : Box n} (h : K.BlocksEnds) : K.BlocksPole :=
  fun g hg hd hp ↦ h g hg (hd.trans (Nat.le_succ _)) hp

namespace Pole

private theorem nonpositive_top {a g : ℝ[X]} (ha : a.Monic) (hd : a.natDegree = n)
    (hgd : g.natDegree ≤ n + 3) (h : ∀ w : ℝ, 0 ≤ Segment.pairing (X * a) g w) :
    g.coeff (n + 3) ≤ 0 := by
  let p := X * (X * (X * a))
  have hm : p.Monic := monic_X.mul (monic_X.mul (monic_X.mul ha))
  have hp : p.natDegree = n + 3 := by
    unfold p
    rw [natDegree_X_mul (monic_X.mul (monic_X.mul ha)).ne_zero,
      natDegree_X_mul (monic_X.mul ha).ne_zero, natDegree_X_mul ha.ne_zero, hd]
  have hg : (-g).natDegree ≤ n + 3 := by simpa using hgd
  have hweak (w : ℝ) (_ : 0 < w) : 0 ≤ ratioRe p (-g) w := by
    have heq : Segment.pairing p (-g) w = w^2 * Segment.pairing (X * a) g w := by
      have hn : Segment.pairing p (-g) w = -Segment.pairing p g w := by
        simp [Segment.pairing, Segment.value]
      rw [hn, show p = X * (X * (X * a)) by rfl, pair_double, neg_mul, neg_neg]
    change 0 ≤ (Segment.value (-g) _ / Segment.value p _).re
    rw [Segment.real_ratio, heq]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (h _)) (Complex.normSq_nonneg _)
  simpa using weak_top_nonneg hm hp hg hweak

private theorem blocks_limit {K : Box n} (hk : K.BlocksEnds)
    {g : ℝ[X]} (hne : g ≠ 0) (hd : g.natDegree ≤ n + 3) (hp : ∀ j, 0 ≤ g.coeff j) :
    ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing (X * a) g w < 0 := by
  by_contra! h
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have htop := le_antisymm (nonpositive_top ha.1 ha.2.1 hd (h _ ha)) (hp _)
  have hdeg : g.natDegree ≤ n + 2 := by
    by_contra! hgt
    have he : g.natDegree = n + 3 := by omega
    exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, he, htop])
  obtain ⟨a, hm, w, hw⟩ := hk g hne hdeg hp
  exact hw.not_ge (h a hm w)

private def FastWitness (K : Box n) (z : ℝ × RowSpace (n + 3)) : Prop :=
  ∃ a, K.Contains a ∧ ∃ w : ℝ,
    Segment.pairing (X * (a + C z.1 * X^(n + 1))) (numeratorPoly z.2) w < 0

private theorem open_fast (K : Box n) : IsOpen {z | FastWitness K z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨a, ha, w, hw⟩
  let f := fun y : ℝ × RowSpace (n + 3) ↦
    Segment.pairing (X * (a + C y.1 * X^(n + 1))) (numeratorPoly y.2) w
  have hc : Continuous f := by
    have hnum := (evaluation_continuous (n := n + 3) (Complex.I * (w : ℂ))).comp
      (continuous_snd (X := ℝ))
    have hden : Continuous (fun y : ℝ × RowSpace (n + 3) ↦
        Segment.value (X * (a + C y.1 * X^(n + 1))) (Complex.I * (w : ℂ))) := by
      simp only [Segment.value, eval₂_mul, eval₂_X, eval₂_add, eval₂_C, Complex.coe_algebraMap]
      fun_prop
    exact Complex.continuous_re.comp (hnum.mul hden.star)
  exact Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
    (show f z < 0 from hw)) (fun _ hy ↦ ⟨a, ha, w, hy⟩)

private theorem fast_of_witnesses {K : Box n} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ x ∈ stdSimplex ℝ (Fin (n + 3 + 1)), FastWitness K (δ, x)) :
    (fast K δ hd).BlocksEnds := by
  intro g hne hdeg hp
  obtain ⟨x, hx, c, hc, heq⟩ := compact_vectors (n := n + 3) hne hdeg hp
  obtain ⟨a, ha, w, hw⟩ := h x hx
  refine ⟨_, scaled_member hd ha, w, ?_⟩
  have hnum (p : ℝ[X]) : Segment.pairing p (C c * g) w = c * Segment.pairing p g w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  have hden (p : ℝ[X]) :
      Segment.pairing (X * (C δ⁻¹ * p)) g w = δ⁻¹ * Segment.pairing (X * p) g w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  change Segment.pairing (X * (a + C δ * X^(n + 1))) (numeratorPoly x) w < 0 at hw
  rw [heq, hnum] at hw
  rw [rescaled, hden]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hd) (neg_of_mul_neg_right hw hc.le)

/-- Adding a fixed high coefficient is possible while preserving the stronger obstruction. -/
theorem next_fast {K : Box n} (hs : K.Stable) (hk : K.BlocksEnds) :
    ∃ (δ : ℝ) (hd : 0 < δ), (fast K δ hd).Stable ∧ (fast K δ hd).BlocksEnds := by
  obtain ⟨ε, hε, hstable⟩ := fast_stable hs
  have hop := isOpen_universal_compact (p := FastWitness K)
    (isCompact_stdSimplex ℝ (Fin (n + 3 + 1))) (open_fast K)
  have hmem : ∀ x ∈ stdSimplex ℝ (Fin (n + 3 + 1)), FastWitness K (0, x) := by
    intro x hx
    simpa only [FastWitness, map_zero, zero_mul, add_zero] using
      blocks_limit hk (polynomial_ne hx) (natDegree_numeratorPoly_le x) (polynomial_nonneg hx)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop 0 hmem
  let δ := min ε r / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hl : δ < min ε r := half_lt_self (lt_min hε hr)
  refine ⟨δ, hd, hstable δ hd (hl.trans_le (min_le_left _ _)),
    fast_of_witnesses hd (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
  exact hl.trans_le (min_le_right _ _)

end Pole
end SPR.General
