import SPR.General.Lift.Exterior

/-!
# Strict interior positivity for one additional numerator degree

For a monic denominator remove the linear polynomial part c s. It
vanishes in real part on the frequency axis and is nonnegative in
the right half-plane because c is nonnegative. The remaining ratio
is proper, so the existing half-plane lemma applies.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ}

private theorem residual_degree {a b : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = n)
    (hb : b.natDegree ≤ n + 1) :
    (b - C (b.coeff (n + 1)) * (X * a)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  rw [coeff_sub, coeff_C_mul]
  rcases eq_or_lt_of_le (show n + 1 ≤ N by omega) with rfl | h
  · have ht : a.coeff n = 1 := by rw [← hd, coeff_natDegree, hm.leadingCoeff]
    rw [coeff_X_mul, ht, mul_one, sub_self]
  · have he : (X * a).coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_X_mul hm.ne_zero, hd]; exact h)
    rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt h), he, mul_zero, sub_self]

theorem high_interior_monic {a b : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = n)
    (hs : IsHurwitz a) (h0 : b ≠ 0) (hb : b.natDegree ≤ n + 1)
    (ht : 0 ≤ b.coeff (n + 1)) (hw : ∀ w : ℝ, 0 ≤ ratioRe a b w)
    {z : ℂ} (hz : 0 < z.re) :
    0 < (Segment.value b z / Segment.value a z).re := by
  let c := b.coeff (n + 1)
  let d := b - C c * (X * a)
  have he (s : ℂ) (hr : 0 ≤ s.re) :
      (Segment.value d s / Segment.value a s).re =
        (Segment.value b s / Segment.value a s).re - c * s.re := by
    have ha := Segment.value_ne_zero hs hr
    have hv : Segment.value d s = Segment.value b s - (c : ℂ) * s * Segment.value a s := by
      simp [d, Segment.value, mul_assoc]
    rw [hv, sub_div, mul_div_cancel_right₀ _ ha, Complex.sub_re, Complex.re_ofReal_mul]
  have hh : ∀ w, 0 ≤ ratioRe a d w := by
    intro w
    change 0 ≤ (Segment.value d (axis w) / Segment.value a (axis w)).re
    rw [he _ (by simp [axis]), show (axis w).re = 0 by simp [axis], mul_zero, sub_zero]
    exact hw w
  have hez := he z hz.le
  change 0 ≤ c at ht
  by_cases hd0 : d = 0
  · have hpos : 0 < c := ht.lt_of_ne (by
      intro e
      have hc : c = 0 := e.symm
      apply h0
      simpa [d, hc] using hd0)
    have hdz : Segment.value d z = 0 := by simp [hd0, Segment.value]
    rw [hdz, zero_div, Complex.zero_re] at hez
    linarith [mul_pos hpos hz]
  · have hpos := weak_ratio_interior hm hd hs (residual_degree hm hd hb) hd0 hh hz
    linarith [mul_nonneg ht hz.le]

/-- The improper limit has a nonnegative slope and may be evaluated
strictly inside the half-plane before division by the old denominator. -/
theorem high_interior {K : RawBox n} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (h0 : b ≠ 0) (hb : b.natDegree ≤ n + 1)
    (ht : 0 ≤ b.coeff (n + 1)) (hw : ∀ w : ℝ, 0 ≤ Segment.pairing a b w)
    {z : ℂ} (hz : 0 < z.re) :
    0 < (Segment.value b z / Segment.value a z).re := by
  obtain ⟨p, hp, r, hr, rfl⟩ := K.projective_of_contains ha
  have he (s : ℂ) :
      (Segment.value b s / Segment.value (C r * p) s).re =
        (Segment.value b s / Segment.value p s).re / r := by
    simp only [Segment.value, eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (r : ℂ),
      div_mul_eq_div_div, Complex.div_ofReal_re]
  have hweak (w : ℝ) : 0 ≤ ratioRe p b w := by
    have h : 0 ≤ (Segment.value b (axis w) / Segment.value (C r * p) (axis w)).re := by
      unfold axis
      rw [Segment.real_ratio]
      exact div_nonneg (hw w) (Complex.normSq_nonneg _)
    rw [he] at h
    simpa only [zero_mul] using! (le_div_iff₀ hr).mp h
  rw [he]
  exact div_pos (high_interior_monic hp.1 hp.2.1 (K.stable_iff_projective.mp hs _ hp)
    h0 hb ht hweak hz) hr

end SPR.General.WideBoxes.RawBox
