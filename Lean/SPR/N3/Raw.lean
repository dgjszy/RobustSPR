import SPR.General.Lift.Even
import SPR.General.Success.Bounds

/-!
# A cubic numerator for every stable raw cubic box

The four-coefficient inequality separates the two required ratios.
A small common value for powers zero and three makes every coefficient
of the cleared spectrum strictly positive, throughout the original box.
-/

namespace SPR.N3

open Polynomial General General.WideBoxes

private theorem parameters (K : RawBox 3) (hs : K.Stable) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧
      e * K.upper 2 < r * K.lower 1 - K.upper 0 ∧
      e * K.upper 1 < K.lower 2 - r * K.upper 3 := by
  have hh : K.upper 0 * K.upper 3 < K.lower 1 * K.lower 2 :=
    K.four_coefficient hs 1 le_rfl (by decide)
  have hu (i) := (K.positive i).trans_le (K.ordered i)
  have hgap : K.upper 0 / K.lower 1 < K.lower 2 / K.upper 3 :=
    (div_lt_div_iff₀ (K.positive 1) (hu 3)).mpr (by rw [mul_comm (K.lower 2)]; exact hh)
  obtain ⟨r, h₁, h₂⟩ := exists_between hgap
  have hr := (div_pos (hu 0) (K.positive 1)).trans h₁
  have hp := sub_pos.mpr ((div_lt_iff₀ (K.positive 1)).mp h₁)
  have hq := sub_pos.mpr ((lt_div_iff₀ (hu 3)).mp h₂)
  obtain ⟨e, he, hev⟩ := exists_between (lt_min (div_pos hp (hu 2)) (div_pos hq (hu 1)))
  exact ⟨r, e, hr, he, (lt_div_iff₀ (hu 2)).mp (hev.trans_le (min_le_left ..)),
    (lt_div_iff₀ (hu 1)).mp (hev.trans_le (min_le_right ..))⟩

/-- No width restriction beyond strict cubic stability, even at the leading position. -/
theorem raw : V 3 := by
  intro K hs
  obtain ⟨r, e, hr, he, h₁, h₂⟩ := parameters K hs
  let b : ℝ[X] := C e + C r * X + X ^ 2 + C e * X ^ 3
  have hb : b.natDegree = 3 := by
    unfold b
    compute_degree!
    exact he.ne'
  refine ⟨b, hb, fun a ha ↦ ?_⟩
  apply (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr
  intro w
  have h4 : a.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have h5 : a.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have h6 : a.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have hlow : 0 < r * a.coeff 1 - a.coeff 0 - e * a.coeff 2 := by
    have hA : K.lower 1 ≤ a.coeff 1 := (ha.2 1).1
    have hB : a.coeff 2 ≤ K.upper 2 := (ha.2 2).2
    have hC : a.coeff 0 ≤ K.upper 0 := (ha.2 0).2
    linarith [mul_le_mul_of_nonneg_left hA hr.le, mul_le_mul_of_nonneg_left hB he.le]
  have hhigh : 0 < a.coeff 2 - r * a.coeff 3 - e * a.coeff 1 := by
    have hA : a.coeff 3 ≤ K.upper 3 := (ha.2 3).2
    have hB : a.coeff 1 ≤ K.upper 1 := (ha.2 1).2
    have hC : K.lower 2 ≤ a.coeff 2 := (ha.2 2).1
    linarith [mul_le_mul_of_nonneg_left hA hr.le, mul_le_mul_of_nonneg_left hB he.le]
  have hsum : Segment.pairing a b w = e * a.coeff 0 +
      (r * a.coeff 1 - a.coeff 0 - e * a.coeff 2) * w ^ 2 +
      (a.coeff 2 - r * a.coeff 3 - e * a.coeff 1) * w ^ 4 + e * a.coeff 3 * w ^ 6 := by
    rw [pairing_sum ha.1.le hb.le]
    norm_num [Finset.sum_range_succ, pairingCoeff_sum, b, h4, h5, h6, coeff_X, coeff_X_pow]
    ring
  have hp : 0 < a.coeff 0 := K.coeff_pos ha 0
  have hq : 0 < a.coeff 3 := K.coeff_pos ha 3
  rw [hsum]
  positivity

/-- Includes nonzero constant denominators and every possible degeneracy. -/
theorem through_three {n : ℕ} (hn : n ≤ 3) : V n := by
  by_cases hz : n = 0
  · subst n
    exact fun K hs ↦ K.constant_solution hs
  by_cases ht : n = 3
  · subst n
    exact raw
  exact fun K hs ↦ synthesize_low_orders (by omega) (by omega) K hs

end SPR.N3
