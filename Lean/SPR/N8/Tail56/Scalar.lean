import SPR.N8.Tail56.Meter

/-!
# The comparison for a linear factor as a dimensionless inequality
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

theorem slow (h : T.fast = false) : T.N = T.n ∧
    T.c = 1 + T.k * (1 - T.z) / T.z ∧ T.d = T.N + T.k * (1 - T.z) / T.z := by
  simp [N,c,d,h]

theorem fast_eq (h : T.fast = true) : T.N = T.n - 1 ∧ T.c = 1 + T.k * (1 - T.z) ∧
    T.d = 2 * T.c - T.k / T.z := by simp [N,c,d,h]

theorem kpos (h : T.fast = true) : 0 ≤ T.k := by
  rw [k,(T.fast_eq h).1]
  linarith only [T.n3]

theorem power : T.weight = 2 * (1 - T.l) + T.k * T.l := by
  unfold weight k
  ring

theorem scalar (hc : 0 < T.c) {u : ℝ} (hu : u ≤ T.z)
    (hl : T.z - 1 + T.l ≤ T.l * u) :
    0 ≤ T.weight * (1 - T.z) + T.l * u * (1 - T.c) := by
  have hz := sub_pos.mpr T.z1
  have hp := sub_pos.mpr T.l1
  cases h : T.fast
  · rw [T.power,(T.slow h).2.1]
    have h₀ : 0 ≤ 2*T.z*(1-T.l)+T.k*T.l*(T.z-u) := by
      rcases le_total 0 T.k with ht|ht
      · have := T.zp
        have := T.lp
        have := sub_nonneg.mpr hu
        positivity
      have ha : 0 < 2*T.z+T.k*(1-T.z) := by
        rw [(T.slow h).2.1] at hc
        have := T.zp
        field_simp at hc
        linarith
      linarith only [mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr hl),mul_pos hp ha]
    have := T.zp
    field_simp
    linarith only [mul_nonneg hz.le h₀]
  · rw [T.power,(T.fast_eq h).2.1]
    linarith only [mul_pos hp hz,mul_nonneg (mul_nonneg (T.kpos h) T.lp.le)
      (mul_pos hz (sub_pos.mpr (hu.trans_lt T.z1))).le]

end Meter

end
end SPR.N8.Tail56
