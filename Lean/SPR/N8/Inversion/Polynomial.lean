import SPR.N8.WeakReference

/-!
# Inverting the octic variable with a common scale

The same reflection of order eight is used on the numerator and denominator.
In particular, a weak numerator of lower degree acquires a zero at the origin.
The frequency formula is used only away from zero. The missing value is
evaluated by the two highest coefficients.
-/

namespace SPR.N8.Inversion

open Polynomial SPR.General

noncomputable section

/-- Reverse the nine coefficients and multiply them by a common scale. -/
def flip (r : ℝ) (a : ℝ[X]) : ℝ[X] := C r * a.reflect 8

variable {r : ℝ} {a b : ℝ[X]}

theorem flip_invol (hr : r ≠ 0) (p : ℝ[X]) : flip r⁻¹ (flip r p) = p := by
  rw [flip,flip,reflect_C_mul,reflect_reflect,← mul_assoc,← map_mul,
    inv_mul_cancel₀ hr,map_one,one_mul]

theorem coeff (r : ℝ) (a : ℝ[X]) {j : ℕ} (hj : j ≤ 8) :
    (flip r a).coeff j = r * a.coeff (8-j) := by
  rw [flip,coeff_C_mul,coeff_reflect,revAt_le hj]

theorem degree_le (r : ℝ) (hd : a.natDegree ≤ 8) : (flip r a).natDegree ≤ 8 :=
  (natDegree_C_mul_le ..).trans (natDegree_reflect_le.trans (max_le le_rfl hd))

theorem degree_eq (hr : r ≠ 0) (hd : a.natDegree ≤ 8) (h : a.coeff 0 ≠ 0) :
    (flip r a).natDegree = 8 := by
  refine (degree_le r hd).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff _ _ le_rfl]
  exact mul_ne_zero hr h

theorem coeff_top (hm : a.Monic) (hd : a.natDegree = 8) : a.coeff 8 = 1 :=
  (congrArg a.coeff hd.symm).trans hm

theorem at_zero (a b : ℝ[X]) : ratioRe a b 0 = b.coeff 0 / a.coeff 0 := by
  simp [ratioRe,eval₂_at_zero,← Complex.ofReal_div]

private theorem value_flip (r : ℝ) (hd : a.natDegree ≤ 8) {z : ℂ} (hz : z ≠ 0) :
    Segment.value (flip r a) z⁻¹ * z ^ 8 = r * Segment.value a z := by
  letI := invertibleOfNonzero hz
  have h : Segment.value (a.reflect 8) z⁻¹ * z ^ 8 = Segment.value a z := by
    simpa [Segment.value,invOf_eq_inv] using
      eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z 8 a hd
  rw [← h]
  simp [Segment.value,flip,eval₂_mul,mul_assoc]

/-- Reversal preserves strict stability when the old top term is nonzero. -/
theorem stable (hr : r ≠ 0) (hm : a.Monic) (hd : a.natDegree = 8)
    (hs : IsHurwitz a) : IsHurwitz (flip r a) := by
  intro z hz
  rw [IsRoot.def,eval_map] at hz
  change Segment.value (flip r a) z = 0 at hz
  have hn : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp [Segment.value,eval₂_at_zero,coeff _ _ (Nat.zero_le 8),coeff_top hm hd,hr] at hz
  have h := value_flip r hd.le (inv_ne_zero hn)
  rw [inv_inv,hz,zero_mul] at h
  have hu : Segment.value a z⁻¹ = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hr)
  have ht := hs z⁻¹ (by rw [IsRoot.def,eval_map]; exact hu)
  rw [Complex.inv_re] at ht
  exact lt_of_not_ge fun hge ↦ ht.not_ge (div_nonneg hge (Complex.normSq_nonneg _))

/-- Real frequency inversion in both polynomials cancels the whole common factor. -/
theorem ratio (hr : r ≠ 0) (ha : a.natDegree ≤ 8) (hb : b.natDegree ≤ 8)
    {w : ℝ} (hw : w ≠ 0) :
    ratioRe (flip r a) (flip r b) (-w⁻¹) = ratioRe a b w := by
  have hn : axis w ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw)
  have hi : axis (-w⁻¹) = (axis w)⁻¹ := by
    simp [axis,mul_comm]
  change (Segment.value (flip r b) (axis (-w⁻¹)) /
    Segment.value (flip r a) (axis (-w⁻¹))).re = _
  rw [hi,← mul_div_mul_right _ _ (pow_ne_zero 8 hn),value_flip r hb hn,
    value_flip r ha hn,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr)]
  rfl

end
end SPR.N8.Inversion
