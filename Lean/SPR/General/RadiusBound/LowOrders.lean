import SPR.General.RadiusBound.Radii
import SPR.General.WideBoxes.Pairing

/-!
# The exact center-dependent numerators at orders one and two

The linear numerator can be the center. The quadratic choice uses only
the center's two lower coefficients. Both work on the closed quarter-radius.
-/
namespace SPR.General.RadiusBound

open Polynomial WideBoxes

noncomputable section

private theorem coefficient_quarter_bounds {n : ℕ} {c a : ℝ[X]} {h : Direction n}
    (hc : c.Monic) (hd : c.natDegree = n) (hH : IsHurwitz c)
    {t : ℝ} {ht : 0 ≤ t} (hsmall : t ≤ hurwitzRadius c h / 4)
    (ha : (box c h t ht).Contains a) (j : Fin n) :
    3/4 * c.coeff j ≤ a.coeff j ∧ a.coeff j ≤ 5/4 * c.coeff j := by
  have hwidth := hurwitzRadius_mul_width_le h hc hd hH j
  have hh := mul_le_mul_of_nonneg_right hsmall (h.nonneg j)
  have hl := (ha.2.2 j).1
  have hu := (ha.2.2 j).2
  simp only [box] at hl hu
  exact ⟨by nlinarith only [hwidth, hh, hl], by nlinarith only [hwidth, hh, hu]⟩

private theorem radius_le_quarter {R t : ℝ} (hR : 0 < R)
    (ht : t ≤ (100 / 749 : ℝ) * R) : t ≤ R / 4 := by nlinarith only [hR, ht]

private theorem coeff_pos_of_center {n : ℕ} {c : ℝ[X]} (hc : c.Monic)
    (hd : c.natDegree = n) (hH : IsHurwitz c) {j : ℕ} (hj : j ≤ n) :
    0 < c.coeff j := Hurwitz.hurwitz_coeff_pos hH (by rw [hc.leadingCoeff]; exact zero_lt_one)
      j (hd ▸ hj)

private theorem center_leading_eq {n : ℕ} {a : ℝ[X]} (hm : a.Monic)
    (hd : a.natDegree = n) : a.coeff n = 1 := by
  rw [← hd, coeff_natDegree, hm.leadingCoeff]

/-- The monic center satisfies the whole claim at order one. -/
theorem order_one (c : ℝ[X]) (hc : c.Monic) (hd : c.natDegree = 1)
    (hH : IsHurwitz c) :
    ∃ b : ℝ[X], b.Monic ∧ b.natDegree = 1 ∧ b.coeff 0 ≠ 0 ∧
      ∀ (h : Direction 1) (t : ℝ) (ht : 0 ≤ t),
        t ≤ (100 / 749 : ℝ) * hurwitzRadius c h →
        ∀ a : ℝ[X], (box c h t ht).Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  have hcp := coeff_pos_of_center hc hd hH (j := 0) (by omega)
  refine ⟨c, hc, hd, hcp.ne', fun h t ht hfrac a ha ↦ ?_⟩
  have hs := stable_at_fraction hc hd hH ht hfrac
  change Segment.FrequencySPR a c
  refine (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr fun w ↦ ?_
  have ha0 := coeff_pos_of_center ha.1 ha.2.1 (hs a ha) (j := 0) (by omega)
  have ha1 := center_leading_eq ha.1 ha.2.1
  have hc1 := center_leading_eq hc hd
  have ha2 : a.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.2.1]; omega)
  have hc2 : c.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)
  rw [pairing_sum ha.2.1.le hd.le]
  have he : ∑ k ∈ Finset.range (1 + 1), pairingCoeff a c k * (w^2)^k =
      c.coeff 0*a.coeff 0+w^2 := by
    norm_num [Finset.sum_range_succ, pairingCoeff_sum, ha1, hc1, ha2, hc2]
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos hcp ha0) (sq_nonneg _)

/-- G104's monic quadratic works in all nonzero ordinary directions. -/
theorem order_two (c : ℝ[X]) (hc : c.Monic) (hd : c.natDegree = 2)
    (hH : IsHurwitz c) :
    ∃ b : ℝ[X], b.Monic ∧ b.natDegree = 2 ∧ b.coeff 0 ≠ 0 ∧
      ∀ (h : Direction 2) (t : ℝ) (ht : 0 ≤ t),
        t ≤ (100 / 749 : ℝ) * hurwitzRadius c h →
        ∀ a : ℝ[X], (box c h t ht).Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  let B := 4*c.coeff 0/c.coeff 1
  let b : ℝ[X] := C (c.coeff 0) + C B*X + X^2
  have hdeg : b.natDegree = 2 := by unfold b; compute_degree!
  have hb2 : b.coeff 2 = 1 := by simp [b, coeff_X_pow, coeff_X]
  have hb0 : b.coeff 0 = c.coeff 0 := by simp [b, coeff_X_pow]
  have hcp := coeff_pos_of_center hc hd hH (j := 0) (by omega)
  have hc1 := coeff_pos_of_center hc hd hH (j := 1) (by omega)
  refine ⟨b, by rw [Monic, ← coeff_natDegree, hdeg, hb2], hdeg, hb0 ▸ hcp.ne',
    fun h t ht hfrac a ha ↦ ?_⟩
  have hs := stable_at_fraction hc hd hH ht hfrac
  have hquarter := radius_le_quarter (hurwitzRadius_pos h hc hd hH) hfrac
  have ha0 := coefficient_quarter_bounds hc hd hH hquarter ha 0
  have ha1 := coefficient_quarter_bounds hc hd hH hquarter ha 1
  have ha2 := center_leading_eq ha.1 ha.2.1
  have ha3 : a.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.2.1]; omega)
  have ha4 : a.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.2.1]; omega)
  have hAp : 0 < a.coeff 0 := (mul_pos (by norm_num) hcp).trans_le ha0.1
  have hBp : 0 < B := div_pos (mul_pos (by norm_num) hcp) hc1
  have hmid : 0 < B*a.coeff 1 - a.coeff 0 - c.coeff 0 := by
    have hh := mul_le_mul_of_nonneg_left ha1.1 hBp.le
    change B*(3/4*c.coeff 1) ≤ B*a.coeff 1 at hh
    have h₁ : B*(3/4*c.coeff 1) = 3*c.coeff 0 := by
      dsimp [B]
      field_simp [hc1.ne']
      <;> ring
    rw [h₁] at hh
    have h₂ : a.coeff 0 ≤ 5/4*c.coeff 0 := ha0.2
    linarith only [hh, h₂, hcp]
  change Segment.FrequencySPR a b
  refine (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr fun w ↦ ?_
  rw [pairing_sum ha.2.1.le hdeg.le]
  have he : ∑ k ∈ Finset.range (2 + 1), pairingCoeff a b k * (w^2)^k =
      c.coeff 0*a.coeff 0 + (B*a.coeff 1-a.coeff 0-c.coeff 0)*w^2 + w^4 := by
    norm_num [Finset.sum_range_succ, pairingCoeff_sum, b, ha2, ha3, ha4, coeff_X_pow, coeff_X]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hcp hAp) (mul_nonneg hmid.le (sq_nonneg _)))
    (by positivity)

end
end SPR.General.RadiusBound
