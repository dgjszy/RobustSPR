import SPR.N9.Narrow.Factors

/-!
# The product in the second-mark penalty has the needed upper bound
-/

namespace SPR.N9.Billing

noncomputable section

open SplitGain PolePair Normal

namespace Site

variable (S : Site)


theorem spare : S.extra ≤ 1 := by
  have h₁ := (div_le_one (S.fac_pos S.LV.le)).mpr (S.fac_anti S.LJ.le)
  exact mul_le_one₀
    (mul_le_one₀ (mul_le_one₀ h₁ (S.fac_pos S.ZV.le).le (S.fac_one S.Zp.le))
      (S.fac_pos S.NV.le).le (S.fac_one S.Np.le))
    (S.fac_pos S.RV.le).le (S.fac_one S.Rp.le)

theorem front_pos : 0 < S.front := mul_pos (pow_pos S.δp _) (div_pos S.Eap S.Ebp)
theorem front_le : S.front ≤ S.δ ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg _) ((div_le_one S.Ebp).mpr
    (S.eWidth.mono S.L.ap.le S.bp.le))

theorem product_bound : S.z * S.fac S.K * S.total S.B ≤ 1 := by
  have hk := S.fac_pos S.KV.le
  have h₁ : S.z * S.fac S.K ≤ 1 :=
    mul_le_one₀ (S.fac_one S.Vp.le) hk.le (S.fac_one S.Kp.le)
  have h₂ : S.z * S.fac S.K ≤ S.q ^ 2 := by
    rw [sq]
    exact mul_le_mul ((S.fac_anti S.yV.le).trans_eq S.facY) S.q_ge hk.le S.qp.le
  have hl := (mul_le_of_le_one_left S.lowp.le h₁).trans S.low_le
  have hh := mul_le_mul_of_nonneg_right h₂ (S.analytic_pos S.Bp.le S.B1).le
  change S.z * S.fac S.K * (S.low + S.high S.B) ≤ 1
  linarith only [hl,hh,S.qeq]

theorem Y_total : S.Y * S.total S.B ≤ S.δ ^ 2 * S.z := by
  have h := S.total_pos S.Bp.le S.B1
  have he := mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg S.front_pos.le (sq_nonneg S.z)) (S.fac_pos S.KV.le).le) S.spare
  rw [S.Y_product]
  refine (mul_le_mul_of_nonneg_right he h.le).trans ?_
  rw [show S.front * S.z ^ 2 * S.fac S.K * S.total S.B =
      S.front * S.z * (S.z * S.fac S.K * S.total S.B) by ring]
  exact (mul_le_of_le_one_right (mul_pos S.front_pos S.zp).le S.product_bound).trans
    (mul_le_mul_of_nonneg_right S.front_le S.zp.le)

theorem margin : S.tax * S.B * (S.Y * S.total S.B) ≤ S.γ S.f₀ := by
  have h₁ : S.tax * (S.B * S.δ) ≤ 1 := by
    have hx : S.B * S.δ ≤ 1 / 4 := by rw [δ]; nlinarith only [sq_nonneg (2 * S.B - 1)]
    exact (mul_le_mul S.tax_cap.le hx (mul_pos S.Bp S.δp).le (by norm_num)).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_left S.Y_total (mul_pos S.tax_pos S.Bp).le).trans ?_
  rw [show S.tax * S.B * (S.δ ^ 2 * S.z) = S.tax * (S.B * S.δ) * (S.δ * S.z) by ring]
  exact (mul_le_of_le_one_left (mul_pos S.δp S.zp).le h₁).trans S.gamma_floor

end Site

end
end SPR.N9.Billing

