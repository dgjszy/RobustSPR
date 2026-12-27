import SPR.N9.PeakReserve.Scaled

/-!
# Two square-difference restrictions in the physical variable

The same product of high gaps is charged in both bounds. Neither
inequality assumes a sign for the difference of the square roots.
-/

noncomputable section
namespace SPR.N9.PeakReserve
open Pencil Split Chord9 Chord9.Free FifthGain
open Pencil.Middle (inverseMax)

theorem homogeneous {z u v : ℝ} (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cost (u / z^2) (v / z^2) = cost u v / z^2 := by
  rw [cost,cost,Real.sqrt_div hu,Real.sqrt_div hv,Real.sqrt_sq hz.le,← sub_div,
    ← div_pow,← max_div_div_right hz.le,zero_div]

theorem vanish {u v : ℝ} (hu : u ≤ v) : cost u v = 0 := by
  rw [cost,max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt hu))]
  norm_num

variable (M : Face)

def gap := (h M - l M) * (h M - I M)

theorem gap_pos : 0 < gap M :=
  mul_pos (sub_pos.mpr (lh M)) (sub_pos.mpr (Secant.hw M))

theorem scaling : lost (M := M) = gap M / z M ^ 2 := by
  unfold lost gap
  rw [← sub_div,← sub_div,div_mul_div_comm,sq]

/-- Upper bound on the inverse gain loss at the actual maximizing index. -/
theorem physical_gain :
    (1 - inverseMax M) * (h M)^2 < cost (s M * P M) (gap M) := by
  have hz := RiseData.zp M
  have hb : both M < s M / z M * (P M / z M) :=
    mul_lt_mul (first_below M) (second_below M).le (right_good M).pos
      ((left_good M).pos.trans (first_below M)).le
  have ht := (charge M).trans_le (mono hb.le le_rfl)
  have hs := RootFee.sp M
  have hp := mul_pos hs (P_pos M)
  change (1 - inverseMax M) * (h M / z M)^2 <
    cost (s M / z M * (P M / z M)) (lost (M := M)) at ht
  rw [scaling,div_mul_div_comm,← sq,homogeneous hz hp.le (gap_pos M).le,div_pow,
    ← mul_div_assoc] at ht
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hz)).mp ht

/-- Both low slopes contribute to the high gap inequality. -/
theorem physical_spread :
    h M * (h M + a M + b₀ M - l M - I M) < 2 * cost (a M * b₀ M) (gap M) := by
  have hz := RiseData.zp M
  have hp := mul_pos (ap M) (bp M)
  have ht := spread M
  change h M / z M * (h M / z M + a M / z M + b₀ M / z M - l M / z M - I M / z M) <
    2 * cost (a M / z M * (b₀ M / z M)) (lost (M := M)) at ht
  rw [scaling,div_mul_div_comm,← sq,homogeneous hz hp.le (gap_pos M).le,← add_div,
    ← add_div,← sub_div,← sub_div,div_mul_div_comm,← sq,← mul_div_assoc] at ht
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hz)).mp ht

theorem gain_one (hu : s M * P M ≤ gap M) : 1 < inverseMax M := by
  have ht := physical_gain M
  rw [vanish hu] at ht
  exact sub_neg.mp (neg_of_mul_neg_left ht (sq_nonneg _))

theorem sum_limit (hu : a M * b₀ M ≤ gap M) :
    h M + a M + b₀ M < l M + I M := by
  have ht := physical_spread M
  rw [vanish hu,mul_zero] at ht
  have hh := (RiseData.zp M).trans ((zl M).trans (lh M))
  linarith only [neg_of_mul_neg_right ht hh.le]

end SPR.N9.PeakReserve
end
