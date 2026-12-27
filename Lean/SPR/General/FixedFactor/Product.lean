import SPR.General.Essential.Tangent
import SPR.Polytope.Common.StableFactor

/-!
# A prescribed factor on every denominator

Multiplication by the same stable real polynomial preserves the contact
coordinates of the lifted weak reference. Coefficients after multiplication
are correlated. No independent enclosure of the products is used.
-/

namespace SPR.General.FixedFactor

open Polynomial WideBoxes Regular Essential RadiusBound Set

noncomputable section

variable {n q : ℕ} {K : RawBox n} {a b g : ℝ[X]} {x : ℝ}

/-- A single numerator, of the exact new degree, for all products. -/
def Solved (K : RawBox n) (g : ℝ[X]) : Prop :=
  ∃ f : ℝ[X], f.natDegree = n + g.natDegree ∧
    ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe (g * a) f w

/-- The scalar sign interpolation problem is independent of the roots of g. -/
def Signs (K : RawBox n) (b : ℝ[X]) (q : ℕ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ n + q - 1 ∧ ∀ R : Node K b, 0 < R.l * P.eval R.x

theorem nz (hg : IsHurwitz g) : g ≠ 0 := by
  intro he
  exact (lt_irrefl (0 : ℝ)) (hg 0 (by simp [IsRoot, he]))

theorem coeff_ne (hg : IsHurwitz g) {i : ℕ} (hi : i ≤ g.natDegree) : g.coeff i ≠ 0 := by
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr (nz hg)) with h | h
  · have hh : IsHurwitz (-g) := by simpa [IsHurwitz, IsRoot] using hg
    have hp := Hurwitz.hurwitz_coeff_pos hh (by simpa using h) i (by simpa using hi)
    simpa using hp.ne'
  · exact (Hurwitz.hurwitz_coeff_pos hg h _ hi).ne'

theorem degree (ha : K.Contains a) (hg : IsHurwitz g) :
    (g * a).natDegree = n + g.natDegree := by
  have he : a ≠ 0 := fun h ↦ (K.coeff_pos ha 0).ne' (by simp [h])
  rw [natDegree_mul (nz hg) he, ha.1, Nat.add_comm]

theorem bound (hd : b.natDegree ≤ n) : (g * b).natDegree ≤ n + g.natDegree :=
  natDegree_mul_le.trans (by omega)

/-- The next-to-leading coefficient remains nonzero even if one endpoint
of the original weak polynomial is lost. -/
theorem lift (H : Weak K b) (hg : IsHurwitz g) {P : ℝ[X]}
    (hd : P.natDegree ≤ n + g.natDegree - 1) :
    ∃ f : ℝ[X], f.natDegree ≤ n + g.natDegree ∧ Loss.det (g * b) f = P := by
  obtain ⟨e, d, he, h, hh⟩ := factor H
  have h' : g * b = X ^ e * (g * d) := by rw [h]; ring
  have hs := Polytope.hurwitz_mul hh hg
  have ht := H.lead.2
  have hn := H.order
  have hd' : (g * b).natDegree = e + (g * d).natDegree := by
    rw [h', natDegree_mul (pow_ne_zero _ X_ne_zero) (nz hs), natDegree_X_pow]
  rw [natDegree_mul (nz hg) H.ne] at hd'
  refine Loss.lift_det (by omega) (bound H.degree) ?_
    (isCoprime_axes_of_hurwitz_factor he h' hs) hd
  have hu : n + g.natDegree - 1 = n + g.natDegree - 1 - e + e := by omega
  rw [h', hu, coeff_X_pow_mul]
  exact coeff_ne hs (by omega)

private theorem multiply (a b g : ℝ[X]) (w : ℝ) :
    Segment.pairing (g * a) (g * b) w =
      Complex.normSq (Segment.value g (axis w)) * Segment.pairing a b w := by
  simp only [Segment.pairing, Segment.value, axis, eval₂_mul, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- The product test differs by a positive scalar at each compact point. -/
theorem rescale (hg : IsHurwitz g) (ha : K.Contains a) (hb : b.natDegree ≤ n)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ rowDot (compactRow (g * a) x) (vec (n + g.natDegree) (g * b)) =
      c * rowDot (compactRow a x) (vec n b) := by
  rcases hx.2.eq_or_lt with rfl | hu
  · refine ⟨g.leadingCoeff ^ 2, sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr (nz hg)), ?_⟩
    rw [rowDot_compactRow_one (degree ha hg).le, rowDot_compactRow_one ha.1.le]
    have hc (p : ℝ[X]) (hp : p.natDegree ≤ n) :
        (g * p).coeff (n + g.natDegree) = g.leadingCoeff * p.coeff n := by
      rw [Nat.add_comm, coeff_mul_add_eq_of_natDegree_le le_rfl hp, coeff_natDegree]
    change (g * b).coeff (n + g.natDegree) * _ = _ * (b.coeff n * _)
    rw [hc _ hb, hc _ ha.1.le]
    ring
  obtain ⟨w, rfl⟩ := finite_compactification_surj hx.1 hu
  have hp := Complex.normSq_pos.mpr (Segment.value_ne_zero hg (z := axis w) (by simp [axis]))
  refine ⟨Complex.normSq (Segment.value g (axis w)) / (1 + w^2)^g.natDegree, by positivity, ?_⟩
  rw [rowDot_at_frequency (degree ha hg).le, rowDot_at_frequency ha.1.le,
    from_vec (bound hb), from_vec hb, multiply, pow_add, div_mul_div_comm]
  ring

end

end SPR.General.FixedFactor
