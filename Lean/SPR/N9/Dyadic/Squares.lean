import SPR.N9.Dyadic.Estimate
import SPR.N9.PeakReserve.Square

/-!
# A rational estimate for both square-root expressions

Use twice the harmonic mean in place of twice the geometric mean.
The bound also applies when either input is zero.
-/

noncomputable section
namespace SPR.N9.Dyadic
open PeakReserve

variable {u v : ℝ}

theorem mean (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 * u * v / (u + v) ≤ 2 * Real.sqrt u * Real.sqrt v := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with he|hp
  · rw [← he,div_zero]; positivity
  rw [div_le_iff₀ hp]
  have hh : 2 * Real.sqrt u * Real.sqrt v ≤ u + v := by
    linarith only [sq_nonneg (Real.sqrt u - Real.sqrt v),Real.sq_sqrt hu,Real.sq_sqrt hv]
  have ht : (2 * Real.sqrt u * Real.sqrt v)^2 = 4 * u * v := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
    ring
  linarith only [ht,mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 2 * Real.sqrt u * Real.sqrt v)]

theorem lower (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u + v + 4 * u * v / (u + v) ≤ (Real.sqrt u + Real.sqrt v)^2 := by
  linarith only [mean hu hv,Real.sq_sqrt hu,Real.sq_sqrt hv]

theorem residue (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cost u v * (u + v + 4 * u * v / (u + v)) ≤ (max 0 (u - v)) ^ 2 := by
  rcases le_total u v with h|h
  · rw [cost,max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact sq_nonneg _
  rw [cost,max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt h)),max_eq_right (sub_nonneg.mpr h)]
  refine (mul_le_mul_of_nonneg_left (lower hu hv) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,show (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v by
    linarith only [Real.sq_sqrt hu,Real.sq_sqrt hv]]

theorem penalty (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cost u v ≤ (max 0 (u - v))^2 * (u + v) / ((u + v)^2 + 4 * u * v) := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with he|hp
  · have : u = 0 := by linarith
    have : v = 0 := by linarith
    subst u
    subst v
    simp [cost]
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (by positivity : 0 ≤ 4 * u * v)
  rw [le_div_iff₀ hd]
  have ht := mul_le_mul_of_nonneg_right (residue hu hv) hp.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hp.ne',← sq] at ht
  exact ht

end SPR.N9.Dyadic
end
