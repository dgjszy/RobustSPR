import SPR.General.RawSupports
import SPR.General.Success.RawRows
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reversing a box without changing the support count

For the fixed carrier degree n, reflection is involutive even for a weak
polynomial whose constant or leading coefficient vanishes. For strict
solutions the two coefficients are positive. Nonzero finite frequencies
use the substitution w ↦ -1/w. At zero the leading ratio supplies the sign.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {K : RawBox n}

/-- A solution always uses the actual order of the sources. -/
def Solved (K : RawBox n) : Prop :=
  ∃ b : ℝ[X], b.natDegree = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- Reorder the independent intervals by reversing their indices. -/
def flip (K : RawBox n) : RawBox n where
  lower i := K.lower i.rev
  upper i := K.upper i.rev
  positive _ := K.positive _
  ordered _ := K.ordered _

@[simp] theorem flip_flip (K : RawBox n) : K.flip.flip = K := by
  simp [flip]

theorem reflected_degree {a : ℝ[X]} (hd : a.natDegree ≤ n) (h0 : a.coeff 0 ≠ 0) :
    (reflect n a).natDegree = n := by
  refine (natDegree_reflect_le.trans (max_le le_rfl hd)).antisymm
    (le_natDegree_of_ne_zero ?_)
  simpa [coeff_reflect, revAt_le] using h0

theorem mem_flip {a : ℝ[X]} (ha : K.Contains a) : K.flip.Contains (reflect n a) := by
  refine ⟨reflected_degree ha.1.le (K.coeff_pos ha 0).ne', ?_⟩
  intro i
  rw [coeff_reflect, revAt_le (Nat.le_of_lt_succ i.isLt)]
  rw [← show (i.rev : ℕ) = n - i.val by rw [Fin.val_rev]; omega]
  exact ha.2 i.rev

theorem stable_flip (hs : K.Stable) : K.flip.Stable := by
  intro p hp z hz
  have hne : z ≠ 0 := by
    intro he
    have h : Segment.value p 0 = 0 := by
      simpa [he, IsRoot, eval_map, Segment.value] using hz
    have hc : p.coeff 0 = 0 := by simpa [Segment.value] using h
    exact (K.flip.coeff_pos hp 0).ne' hc
  have ha : K.Contains (reflect n p) := by simpa only [flip_flip] using mem_flip hp
  letI : Invertible z := invertibleOfNonzero hne
  have h : ((reflect n p).map (algebraMap ℝ ℂ)).IsRoot z⁻¹ := by
    rw [Polynomial.IsRoot, eval_map, ← invOf_eq_inv,
      eval₂_reflect_eq_zero_iff _ _ _ _ hp.1.le]
    simpa [IsRoot, eval_map] using hz
  have hh := hs _ ha _ h
  rw [Complex.inv_re] at hh
  exact neg_of_div_neg_left hh (Complex.normSq_nonneg z)

theorem value_flip {p : ℝ[X]} (hd : p.natDegree ≤ n) {z : ℂ} (hz : z ≠ 0) :
    Segment.value (reflect n p) z⁻¹ * z^n = Segment.value p z := by
  letI : Invertible z := invertibleOfNonzero hz
  simpa only [Segment.value, invOf_eq_inv] using
    eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z n p hd

theorem inv_axis (w : ℝ) : (axis w)⁻¹ = axis (-w⁻¹) := by
  simp [axis, Complex.inv_I, mul_comm]

theorem ratio_flip {a b : ℝ[X]} (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    {w : ℝ} (hw : w ≠ 0) :
    ratioRe a b w = ratioRe (reflect n a) (reflect n b) (-w⁻¹) := by
  have hne := axis_ne_zero hw
  change (Segment.value b (axis w) / Segment.value a (axis w)).re =
    (Segment.value (reflect n b) (axis (-w⁻¹)) /
      Segment.value (reflect n a) (axis (-w⁻¹))).re
  rw [← value_flip hb hne, ← value_flip ha hne, mul_div_mul_right _ _ (pow_ne_zero _ hne),
    inv_axis w]

theorem zero_pos {a b : ℝ[X]} (ha : K.Contains a) (hp : 0 < ratioRe a b 0) :
    0 < b.coeff 0 := by
  have h : 0 < b.coeff 0 / a.coeff 0 := by
    simpa [ratioRe, Complex.div_ofReal_re] using hp
  exact (div_pos_iff_of_pos_right (K.coeff_pos ha 0)).mp h

theorem ratio_zero {a b : ℝ[X]} (ha : K.Contains a) (hb : 0 < b.coeff 0) :
    0 < ratioRe a b 0 := by
  simpa [ratioRe, Complex.div_ofReal_re] using div_pos hb (K.coeff_pos ha 0)

theorem solved_flip (hs : K.Stable) (h : K.Solved) : K.flip.Solved := by
  obtain ⟨b, hd, hb⟩ := h
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hc := zero_pos ha (hb _ ha 0)
  have hne : b ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨p, hp, _⟩ := K.projective_of_contains ha
  have ht := Pole.coeff_nonneg hp.1 hp.2.1 (K.stable_iff_projective.mp hs _ hp)
    hd hne ((K.ratio_iff_projective b).mp hb _ hp) n
  have ht' : 0 < b.coeff n := ht.lt_of_ne (by
    rw [← hd, coeff_natDegree]
    exact (leadingCoeff_ne_zero.mpr hne).symm)
  refine ⟨_, reflected_degree hd.le hc.ne', fun a ha w ↦ ?_⟩
  by_cases hw : w = 0
  · subst w
    apply ratio_zero ha
    rwa [coeff_reflect, revAt_zero]
  · rw [ratio_flip ha.1.le (reflected_degree hd.le hc.ne').le hw, reflect_reflect]
    exact hb _ (by simpa only [flip_flip] using mem_flip ha) _

/-- The same existence decision holds in either reading direction. -/
theorem solved_iff_flip (hs : K.Stable) : K.Solved ↔ K.flip.Solved :=
  ⟨solved_flip hs, fun h ↦ by simpa only [flip_flip] using solved_flip (stable_flip hs) h⟩

end SPR.General.WideBoxes.RawBox
