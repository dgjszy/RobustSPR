import SPR.N7.EightTailNormalization
import SPR.N8.Translation.Box

/-!
# A tail contact and the translated cubic width

Use the first true upper-even root as the origin of the reflection.
In this coordinate the common product has the zero needed in the
projective comparison. The octic width is cubic and has no extra
frequency factor. Its Taylor coefficients are still nonnegative.
-/

namespace SPR.N8.Reflection

open Polynomial SPR.General
open SPR.N7 (rootChart eightTailRawPrice eightTailRawPrice_reflection)

/-- A polynomial of degree at most three with nonnegative coefficients,
divided by the cube of its argument, decreases weakly on the positive ray. -/
theorem width_ratio {D : ℝ[X]} (hd : D.natDegree ≤ 3) (hc : ∀ i, 0 ≤ D.coeff i)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : D.eval y / y^3 ≤ D.eval x / x^3 := by
  have hy := hx.trans_le hxy
  have expand (z : ℝ) (hz : 0 < z) :
      D.eval z / z^3 = D.coeff 0 / z^3 + D.coeff 1 / z^2 + D.coeff 2 / z + D.coeff 3 := by
    rw [eval_eq_sum_range' (show D.natDegree < 4 from Nat.lt_succ_of_le hd)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
    field_simp
  rw [expand y hy,expand x hx]
  exact add_le_add_left (add_le_add (add_le_add
    (div_le_div_of_nonneg_left (hc 0) (pow_pos hx 3) (pow_le_pow_left₀ hx.le hxy 3))
    (div_le_div_of_nonneg_left (hc 1) (pow_pos hx 2) (pow_le_pow_left₀ hx.le hxy 2)))
    (div_le_div_of_nonneg_left (hc 2) hx hxy)) _

private theorem contradiction_of_price {D P S : ℝ[X]} {d z : ℝ}
    (hD : D.natDegree ≤ 3) (hc : ∀ i, 0 ≤ D.coeff i)
    (hd : 0 < d) (hdz : d < z) (hPd : P.eval d < 0) (hPz : P.eval z < 0)
    (hweak : 0 ≤ S.eval d + P.eval d * D.eval d)
    (hcontact : S.eval z + P.eval z * D.eval z = 0)
    (hprice : S.eval d / (-d ^ 3 * P.eval d) < S.eval z / (-z ^ 3 * P.eval z)) :
    False := by
  have hz := hd.trans hdz
  have hd₀ : 0 < -d ^ 3 * P.eval d :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hd _)) hPd
  have hz₀ : 0 < -z ^ 3 * P.eval z :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hz _)) hPz
  have hVd : D.eval d / d ^ 3 ≤ S.eval d / (-d ^ 3 * P.eval d) := by
    apply (div_le_div_iff₀ (pow_pos hd _) hd₀).mpr
    linear_combination d ^ 3 * hweak
  have hVz : S.eval z / (-z ^ 3 * P.eval z) = D.eval z / z ^ 3 := by
    apply (div_eq_div_iff hz₀.ne' (pow_pos hz _).ne').mpr
    linear_combination z ^ 3 * hcontact
  exact (hVd.trans_lt (hprice.trans_eq hVz)).not_ge (width_ratio hD hc hd hdz.le)

/-- The two-root modulus bound excludes the last contact on the
other even endpoint. Only the upper double contacts enter the price. -/
theorem no_tail {D P₀ S : ℝ[X]}
    (hD : D.natDegree ≤ 3) (hc : ∀ i, 0 ≤ D.coeff i)
    {u v b c p q τ r z : ℝ} {ζ : ℂ}
    (hr : r < 0) (hu : 0 < u) (hub : u < b) (hbc : b < c) (hcp : c < p)
    (hpv : p < v) (hvq : v < q) (hqτ : q < τ) (hτz : τ < z) (hζ : ζ ≠ (v : ℂ))
    (hM : rootChart u v τ * (-rootChart u v p) / (-rootChart u v c) ≤
      ‖rootChart (u : ℂ) (v : ℂ) ζ‖)
    (hP : ∀ t : ℝ, P₀.eval t = (p - t) * (q - t) * (τ - t))
    (hS : ∀ t : ℝ, S.eval t = (t - r) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2)
    (hweak : ∀ t : ℝ, 0 < t → 0 ≤ S.eval t + P₀.eval t * D.eval t)
    (hcontact : S.eval z + P₀.eval z * D.eval z = 0) : False := by
  obtain ⟨d, hpd, hdv, hprice⟩ :=
    eightTailRawPrice_reflection hr hu hub hbc hcp hpv hvq hqτ hτz hζ hM
  have hd : 0 < d := hu.trans (hub.trans (hbc.trans (hcp.trans hpd)))
  have hdq := hdv.trans hvq
  have hdz := hdq.trans (hqτ.trans hτz)
  have hPd : P₀.eval d < 0 := by
    rw [hP]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hpd) (sub_pos.mpr hdq))
      (sub_pos.mpr (hdq.trans hqτ))
  have hPz : P₀.eval z < 0 := by
    rw [hP]
    exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (hpv.trans (hvq.trans (hqτ.trans hτz))))
        (sub_neg.mpr (hqτ.trans hτz))) (sub_neg.mpr hτz)
  have hraw (t : ℝ) : S.eval t / (-t ^ 3 * P₀.eval t) = eightTailRawPrice b c p q τ r ζ t := by
    rw [hP, hS, eightTailRawPrice]
    congr 1
    ring
  exact contradiction_of_price hD hc hd hdz hPd hPz (hweak d hd) hcontact (by
    rw [hraw d, hraw z]
    exact hprice)

end SPR.N8.Reflection
