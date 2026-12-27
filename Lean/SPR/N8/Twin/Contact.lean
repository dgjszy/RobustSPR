import SPR.N8.Twin.Mass

/-!
# Reading the odd width at the second row

The contact is a local minimum of the difference. Only the value and
the first derivative agree at this point.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

open Early Set Filter

theorem normalized (A : Pair) {t : ℝ} (ha : 0 < A.val t) :
    HasDerivAt A.val (A.val t * (2 * (t - A.m) / A.val t)) t := by
  rw [mul_div_cancel₀ _ ha.ne']
  exact A.deriv t

theorem constant (s t : ℝ) : HasDerivAt (fun _ : ℝ ↦ s) (s * 0) t := by
  rw [mul_zero]
  exact hasDerivAt_const _ _

theorem reading_b :
    2 * (P.b - P.A.m) / P.A.val P.b + 2 * (P.b - P.B.m) / P.B.val P.b - 2 / (P.v - P.b) -
      2 / (P.u - P.b) =
      1 / P.b - 1 / (P.c - P.b) - 1 / (P.d - P.b) - 1 / (P.j - P.b) + slope P.D P.b := by
  have h := P.both P.bp P.sb
  have h₁ := normalized_deriv_mul (constant (S.coeff 8) P.b) (normalized P.A h.1)
  have h₂ := normalized_deriv_mul h₁ (normalized P.B h.2)
  have h₃ := normalized_deriv_mul h₂
    (normalized_deriv_gap_sq P.b P.v (sub_pos.mpr (P.bu.trans P.uv)).ne')
  have h₄ := normalized_deriv_mul h₃
    (normalized_deriv_gap_sq P.b P.u (sub_pos.mpr P.bu).ne')
  have hg := normalized_deriv_mul
    (normalized_deriv_gap P.b P.c (sub_pos.mpr P.bc).ne')
    (normalized_deriv_gap P.b P.d (sub_pos.mpr P.bd).ne')
  have hh := normalized_deriv_mul hg (normalized_deriv_gap P.b P.j (sub_pos.mpr P.bj).ne')
  have hi : HasDerivAt (fun t : ℝ ↦ t) (P.b*(1/P.b)) P.b := by
    rw [mul_div_cancel₀ _ P.bp.ne']
    exact hasDerivAt_id' _
  have hj := normalized_deriv_mul hi (normalized_deriv_mul (constant P.m P.b) hh)
  have hk := normalized_deriv_mul hj (poly_deriv (P.dw.pos _ P.bp))
  have hm : IsLocalMin (fun z ↦ S.eval z-z*(P.m*third P.toLayout z)*P.D.eval z) P.b := by
    filter_upwards [Ioi_mem_nhds P.bp] with z hz
    rw [P.tangent,sub_self]
    exact P.other z hz
  simp_rw [P.fact,third] at hm
  have hr := hm.hasDerivAt_eq_zero (h₄.sub hk)
  have he := P.tangent
  unfold third at he
  rw [← P.fact,← he,← mul_sub,mul_eq_zero] at hr
  have hl := hr.resolve_left P.sb.ne'
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl]

theorem slope_d : slope P.D P.b ≤ 4 / P.b := by
  rw [Middle.slope,div_le_div_iff₀ (P.dw.pos _ P.bp) P.bp]
  have hd := P.dw.degree
  have hd' := P.D.natDegree_derivative_le
  rw [eval_eq_sum_range' (show P.D.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show P.D.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have hb := P.bp
  have hp := P.dw.coeff
  linarith only [hp 0,mul_nonneg (hp 1) hb.le,mul_nonneg (hp 2) (sq_nonneg P.b),
    mul_nonneg (hp 3) (pow_nonneg hb.le 3)]

end Data

end
end SPR.N8.Twin
