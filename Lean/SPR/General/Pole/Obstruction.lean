import SPR.General.CompactRows
import SPR.General.RadiusBound.Axes

/-!
# A single extra pole for support-preserving propagation

A numerator g divided by s represents one extra Laurent coefficient.
Only nonnegative coefficients are needed. The proper strict synthesis
problem embeds into this test by g = s b. The zero-constant limit of a
slow extension removes its second pole using just the sign at zero.
-/

namespace SPR.General

open Polynomial Set Filter
open scoped Topology

/-- Finite-axis obstruction allowing one pole at zero. The tests cover
all nonzero nonnegative vectors of the indicated bounded degree. -/
def Box.BlocksPole {n : ℕ} (K : Box n) : Prop :=
  ∀ g : ℝ[X], g ≠ 0 → g.natDegree ≤ n + 1 → (∀ j, 0 ≤ g.coeff j) →
    ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing (X * a) g w < 0

namespace Pole

theorem pair_shift (a g : ℝ[X]) (w : ℝ) :
    Segment.pairing (X * a) (X * g) w = w^2 * Segment.pairing a g w := by
  simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

theorem pair_double (a g : ℝ[X]) (w : ℝ) :
    Segment.pairing (X * (X * a)) g w = -(w^2) * Segment.pairing a g w := by
  simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

/-- A nonzero exact-order strict numerator has nonnegative coefficients. -/
theorem coeff_nonneg {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (hb : b.natDegree = n)
    (h0 : b ≠ 0) (hr : ∀ w : ℝ, 0 < ratioRe a b w) (j : ℕ) : 0 ≤ b.coeff j := by
  have hw (w : ℝ) := (hr w).le
  have htop : 0 < b.leadingCoeff := by
    refine lt_of_le_of_ne ?_ (leadingCoeff_ne_zero.mpr h0).symm
    rw [leadingCoeff, hb]
    exact weak_top_nonneg ha hd hb.le (fun w _ ↦ hw w)
  have hh : IsHurwitz b := by
    intro z hz
    have hval : Segment.value b z = 0 := by simpa [IsRoot, eval_map, Segment.value] using hz
    by_contra! h
    have hp : 0 < (Segment.value b z / Segment.value a z).re := by
      rcases h.eq_or_lt with he | he
      · have hz' : z = Complex.I * (z.im : ℂ) := by
          apply Complex.ext <;> simp [← he]
        rw [hz']
        exact hr z.im
      · exact weak_ratio_interior ha hd hs hb.le h0 hw he
    simp [hval] at hp
  by_cases hj : j ≤ b.natDegree
  · exact (Hurwitz.hurwitz_coeff_pos hh htop j hj).le
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]

/-- Every strict solution of the original order would pass the pole tests. -/
theorem excludes {n : ℕ} {K : Box n} (hs : K.Stable) (hk : K.BlocksPole) :
    ¬ ∃ b : ℝ[X], b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  rintro ⟨b, hd, hr⟩
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have h0 : b ≠ 0 := by
    intro h
    simpa [h, ratioRe] using hr _ ha 0
  have hnn : ∀ j, 0 ≤ (X * b).coeff j := by
    rintro (_ | j)
    · simp
    · rw [coeff_X_mul]
      exact coeff_nonneg ha.1 ha.2.1 (hs _ ha) hd h0 (hr _ ha) j
  have hdeg : (X * b).natDegree ≤ n + 1 := by
    rw [natDegree_X_mul h0, hd]
  obtain ⟨a, hmem, w, hneg⟩ := hk _ (mul_ne_zero X_ne_zero h0) hdeg hnn
  rw [pair_shift] at hneg
  have hp := (Segment.frequencySPR_iff_pairing_pos (hs _ hmem)).mp (hr _ hmem) w
  exact hneg.not_ge (mul_nonneg (sq_nonneg w) hp.le)

private theorem pairing_zero (a g : ℝ[X]) :
    Segment.pairing a g 0 = g.coeff 0 * a.coeff 0 := by
  simp [Segment.pairing, Segment.value, Complex.mul_re]

/-- At the singular limit, a nonnegative constant term cannot pay for a double pole. -/
theorem blocks_at_zero {n : ℕ} {K : Box n} (hs : K.Stable) (hk : K.BlocksPole)
    {g : ℝ[X]} (hne : g ≠ 0) (hd : g.natDegree ≤ n + 2) (hp : ∀ j, 0 ≤ g.coeff j) :
    ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing (X * (X * a)) g w < 0 := by
  by_contra! h
  have hle (a : ℝ[X]) (ha : K.Contains a) (w : ℝ) (hw : w ≠ 0) :
      Segment.pairing a g w ≤ 0 := by
    have ht := h a ha w
    rw [pair_double, neg_mul, neg_nonneg] at ht
    exact nonpos_of_mul_nonpos_right ht (sq_pos_of_ne_zero hw)
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have hzero : g.coeff 0 = 0 := by
    let a := monicPoly K.lower
    have hc : Continuous (Segment.pairing a g) := by
      have hval (p : ℝ[X]) : Continuous (Segment.value p) := p.continuous_eval₂ _
      unfold Segment.pairing
      fun_prop
    have hl : Segment.pairing a g 0 ≤ 0 := le_of_tendsto
      (hc.continuousAt.continuousWithinAt (s := {0}ᶜ))
      (eventually_mem_nhdsWithin.mono (fun w hw ↦ hle a ha w hw))
    rw [pairing_zero] at hl
    have hp0 := Hurwitz.hurwitz_coeff_pos (hs _ ha)
      (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
    exact le_antisymm (nonpos_of_mul_nonpos_left hl hp0) (hp 0)
  have heq : X * g.divX = g := by simpa [hzero] using X_mul_divX_add g
  have hg : g.divX ≠ 0 := fun hz ↦ hne (by simpa [hz] using heq.symm)
  have hgdeg : g.divX.natDegree ≤ n + 1 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  obtain ⟨a, ham, w, hw⟩ := hk _ hg hgdeg (fun j ↦ by rw [coeff_divX]; exact hp _)
  have hn := h a ham w
  rw [← heq, pair_shift] at hn
  have hw0 : w ≠ 0 := by
    intro he
    simp [he, Segment.pairing, Segment.value] at hw
  exact (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hw0) hw).not_ge hn

end Pole
end SPR.General
