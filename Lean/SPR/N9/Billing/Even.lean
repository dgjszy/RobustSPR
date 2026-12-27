import SPR.N9.Billing.Shares
import SPR.N9.Laurent.Mean

/-!
# Two one-sided monomial comparisons at the same width
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


open SPR.N8.Tail56
open SPR.N8.Tail56.Price (coeff exponent values)

def j₀ := mean S.E S.a
def j₁ := mean S.E S.b
def scale := 1 + S.B * S.n
def pad := 1 + S.j₀ / 4 * (S.scale ^ 4 - 1)

theorem Eap : 0 < S.E.eval S.a := S.eWidth.pos S.a S.L.ap
theorem Ebp : 0 < S.E.eval S.b := S.eWidth.pos S.b S.bpos
theorem jn : 0 ≤ S.j₀ := (Laurent.range S.eWidth S.L.ap).1
theorem j4 : S.j₀ ≤ 4 := (Laurent.range S.eWidth S.L.ap).2
theorem jn' : 0 ≤ S.j₁ := (Laurent.range S.eWidth S.bpos).1
theorem j4' : S.j₁ ≤ 4 := (Laurent.range S.eWidth S.bpos).2
theorem mono : S.j₀ ≤ S.j₁ := Laurent.monotone S.eWidth S.L.ap S.bp
theorem scale_gt : 1 < S.scale := lt_add_of_pos_right _ (mul_pos S.Bp S.np)
theorem scale_pos : 0 < S.scale := one_pos.trans S.scale_gt
theorem scale_eq : S.a * S.scale = S.b := by
  have he := S.L.ap
  rw [scale,B,n]
  field_simp
  ring
theorem pad_one : 1 ≤ S.pad :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg S.jn (by norm_num))
    (sub_nonneg.mpr (one_le_pow₀ S.scale_gt.le)))
theorem pad_pos : 0 < S.pad := one_pos.trans_le S.pad_one

theorem e_eq : S.e = S.n * S.j₀ := by
  have he := S.L.ap
  rw [e,n,j₀,mean]
  unfold SPR.N8.Middle.slope
  field_simp

theorem eb_eq : S.eb * S.scale = S.n * S.j₁ := by
  have he := S.L.ap
  rw [eb,n,j₁,mean,← S.scale_eq]
  unfold SPR.N8.Middle.slope
  field_simp

theorem low_eb : S.e / S.scale ≤ S.eb := by
  rw [div_le_iff₀ S.scale_pos,S.eb_eq,S.e_eq]
  exact mul_le_mul_of_nonneg_left S.mono S.np.le

theorem e4 : S.e ≤ 4 * S.n := by rw [S.e_eq]; linarith only [mul_le_mul_of_nonneg_left S.j4 S.np.le]
theorem eb4 : S.eb ≤ 4 * S.n := by
  have hh := mul_le_mul_of_nonneg_left S.j4' S.np.le
  linarith only [hh,S.eb_eq,mul_le_mul_of_nonneg_left S.scale_gt.le S.ebn]

theorem eval_a : S.j₀ * S.E.eval S.a = S.a * S.E.derivative.eval S.a :=
  div_mul_cancel₀ _ S.Eap.ne'
theorem eval_b : S.j₁ * S.E.eval S.b = S.b * S.E.derivative.eval S.b :=
  div_mul_cancel₀ _ S.Ebp.ne'

theorem tangent : S.j₁ * S.E.eval S.b ≤ S.j₀ * S.E.eval S.a * S.scale ^ 4 := by
  rw [S.eval_a,S.eval_b,← (values S.eWidth.degree S.a).2,← (values S.eWidth.degree S.b).2,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := pow_le_pow_right₀ S.scale_gt.le (show exponent i ≤ 4 by fin_cases i <;> decide)
  rw [← S.scale_eq,mul_pow]
  have h₂ := mul_nonneg (S.eWidth.coeff (exponent i)) (pow_nonneg S.L.ap.le (exponent i))
  have h₃ := mul_nonneg h₂ (Nat.cast_nonneg (α := ℝ) (exponent i))
  convert! mul_le_mul_of_nonneg_left h₁ h₃ using 1
  unfold Price.coeff
  ring

theorem complement :
    (4 - S.j₀) * S.E.eval S.a ≤ (4 - S.j₁) * S.E.eval S.b := by
  have he (x : ℝ) : 4 * S.E.eval x - x * S.E.derivative.eval x =
      ∑ i, Price.coeff S.E i * x ^ exponent i * (4 - (exponent i : ℝ)) := by
    rw [← (values S.eWidth.degree x).1,← (values S.eWidth.degree x).2,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sub_mul,sub_mul,S.eval_a,S.eval_b,he,he]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ S.L.ap.le S.bp.le _) (S.eWidth.coeff (exponent i)))
  fin_cases i <;> norm_num [exponent]

end Site

end
end SPR.N9.Billing

