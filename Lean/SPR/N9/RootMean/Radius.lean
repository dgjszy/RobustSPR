import SPR.N9.RootMean.Pair
import SPR.N9.TwoPoles.Cap

/-!
# A common quadratic gives a Lipschitz estimate for two amplitudes
-/
namespace SPR.N9.RootMean
noncomputable section
open SPR.N8 Real

theorem radius {N : Twin.Pair} {r s k : ℝ} (hr : 0 < N.val r) (hs : 0 < N.val s)
    (hm : 0 ≤ N.m) (he : r ≤ s) (hk : 0 < k) (hu : k ≤ 1) :
    √(k * N.val r) ≤ √(k * N.val s) + (s - r) := by
  have hx : (N.m - s)^2 ≤ N.val s := by
    unfold Twin.Pair.val Twin.quad
    linarith only [N.bound hm]
  have hy : N.m - s ≤ √(N.val s) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rwa [sq_sqrt hs.le]
  have hz : √(N.val r) ≤ √(N.val s) + (s - r) := by
    apply le_of_sq_le_sq _ (add_nonneg (sqrt_nonneg _) (sub_nonneg.mpr he))
    rw [sq_sqrt hr.le,add_sq,sq_sqrt hs.le]
    have hv : N.val r = N.val s + 2 * (s - r) * (N.m - s) + (s - r)^2 := by
      unfold Twin.Pair.val Twin.quad
      ring
    linarith only [hv, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr he)]
  rw [sqrt_mul hk.le, sqrt_mul hk.le]
  refine (mul_le_mul_of_nonneg_left hz (sqrt_nonneg k)).trans ?_
  rw [mul_add]
  exact add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr he)
    (by simpa using sqrt_le_sqrt hu)) _

theorem amplitude {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x)
    (he : p * x ^ 2 = q * (y ^ 2) ^ 2) :
    √p = √q * y ^ 2 / x := by
  have hv := congrArg Real.sqrt he
  rwa [sqrt_mul hp, sqrt_mul hq, sqrt_sq hx.le, sqrt_sq (sq_nonneg _),
    ← eq_div_iff hx.ne'] at hv

end
end SPR.N9.RootMean
