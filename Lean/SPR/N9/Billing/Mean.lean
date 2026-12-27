import SPR.N9.Billing.Even

/-!
# The common extremal scale for both width slopes and their quotient
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


open SPR.N8.Tail56
open SPR.N8.Tail56.Price (exponent values)

theorem upper_eb : S.eb * S.pad ≤ S.e * S.scale ^ 3 := by
  have h₁ := mul_le_mul_of_nonneg_left S.complement S.jn'
  have h₂ := mul_le_mul_of_nonneg_left S.tangent (sub_nonneg.mpr S.j4')
  have h₃ : S.j₁ * S.pad ≤ S.j₀ * S.scale ^ 4 := by
    apply le_of_mul_le_mul_right _ S.Eap
    rw [pad]
    linarith only [h₁,h₂]
  apply le_of_mul_le_mul_right _ S.scale_pos
  rw [mul_right_comm,S.eb_eq,S.e_eq]
  linarith only [mul_le_mul_of_nonneg_left h₃ S.np.le]

private theorem chord {j : ℕ} (hj : j ≤ 4) {r : ℝ} (hr : 1 ≤ r) :
    4 * r ^ j ≤ 4 + j * (r ^ 4 - 1) := by
  have h₁ := sub_nonneg.mpr hr
  generalize he : r - 1 = y at h₁
  have he' : r = y + 1 := by linarith only [he]
  rw [he']
  interval_cases j <;> norm_num <;>
    linarith only [sq_nonneg y,pow_nonneg h₁ 3,pow_nonneg h₁ 4]

theorem width_ratio : S.E.eval S.b ≤ S.E.eval S.a * S.pad := by
  have he : 4 * S.E.eval S.b ≤ 4 * S.E.eval S.a +
      (S.a * S.E.derivative.eval S.a) * (S.scale ^ 4 - 1) := by
    rw [← (values S.eWidth.degree S.a).1,← (values S.eWidth.degree S.a).2,
      ← (values S.eWidth.degree S.b).1,Finset.mul_sum,Finset.mul_sum,
      Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h₁ := chord (show exponent i ≤ 4 by fin_cases i <;> decide) S.scale_gt.le
    have h₂ := mul_nonneg (S.eWidth.coeff (exponent i)) (pow_nonneg S.L.ap.le (exponent i))
    rw [← S.scale_eq,mul_pow]
    unfold Price.coeff
    linarith only [mul_le_mul_of_nonneg_left h₁ h₂]
  rw [← S.eval_a] at he
  rw [pad]
  linarith only [he]

end Site

end
end SPR.N9.Billing

