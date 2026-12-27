import SPR.N9.Billing.Core

/-!
# Tangent comparison at either endpoint of a positive price term
-/

namespace SPR.N9.Billing

noncomputable section


namespace Site

variable (S : Site) {x y f T : ℝ}

def angle (y : ℝ) := (S.V - y) / (1 - S.B * y)

theorem cost_diff (hx : x ≤ S.V) (hy : y ≤ S.V) (f : ℝ) :
    S.B * (S.cost f x - S.cost f y) =
      (x - y) * (1 - S.γ f / ((1 - S.B * x) * (1 - S.B * y))) := by
  have h₁ := good S.Bp.le S.B1 (hx.trans S.V1.le)
  have h₂ := good S.Bp.le S.B1 (hy.trans S.V1.le)
  have hb := S.Bp
  rw [cost,cost,hat,hat,mul_sub,mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ hb.ne']
  generalize S.B = b at h₁ h₂ ⊢
  have hx' : 0 < 1 - x*b := by rwa [mul_comm x b]
  have hy' : 0 < 1 - y*b := by rwa [mul_comm y b]
  field_simp [h₁.ne',h₂.ne',hx'.ne',hy'.ne']
  ring

theorem chord (hf : f ≤ S.V) (hy : y ≤ x) (hx : x ≤ S.V) :
    (x - y) * (S.cost f S.V - S.cost f y) ≤ (S.V - y) * (S.cost f x - S.cost f y) := by
  have hv := hy.trans hx
  apply le_of_mul_le_mul_left _ S.Bp
  rw [mul_left_comm,S.cost_diff le_rfl hv f,mul_left_comm S.B,S.cost_diff hx hv f]
  have hm := mul_pos S.zp (good S.Bp.le S.B1 (hv.trans S.V1.le))
  have hn := mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hx S.Bp.le) 1) (good S.Bp.le S.B1 (hv.trans S.V1.le)).le
  have ht := div_le_div_of_nonneg_left (S.γp hf).le hm hn
  rw [← mul_assoc,← mul_assoc,mul_comm (x - y) (S.V - y)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (mul_nonneg
    (sub_nonneg.mpr hv) (sub_nonneg.mpr hy))

theorem cost_V (eq : S.γ f = S.z * (S.δ + S.B * T)) :
    S.cost f S.V = S.V * (1 - T) := by
  rw [cost,hat,eq]
  change (S.V - S.z * (S.δ + S.B * T) * (S.V / S.z)) / S.B = _
  rw [div_eq_iff S.Bp.ne']
  have h : S.z * (S.δ + S.B * T) * (S.V / S.z) = (S.δ + S.B * T) * S.V := by
    rw [mul_comm S.z _,mul_assoc,mul_div_cancel₀ _ S.zp.ne']
  rw [h,δ]
  ring

theorem cost_edge (eq : S.γ f = S.z * (S.δ + S.B * T)) (hy : y ≤ S.V) :
    S.cost f S.V - S.cost f y = (S.V - y) * S.angle y + (1 - S.V - T) * S.angle y := by
  have hb := S.Bp
  have hz := S.zp
  have h₁ := good S.Bp.le S.B1 (hy.trans S.V1.le)
  apply mul_left_cancel₀ hb.ne'
  rw [S.cost_diff le_rfl hy,eq]
  have hc : S.z * (S.δ + S.B * T) / ((1 - S.B * S.V) * (1 - S.B * y)) =
      (S.δ + S.B * T) / (1 - S.B * y) := mul_div_mul_left _ _ hz.ne'
  rw [hc,angle,δ]
  generalize S.B = b at h₁ ⊢
  have hy' : 0 < 1 - y*b := by rwa [mul_comm y b]
  field_simp [h₁.ne',hy'.ne']
  ring

theorem cost_lower (eq : S.γ f = S.z * (S.δ + S.B * T)) (hy : y ≤ S.V) :
    S.z * S.angle y ^ 2 + (1 - S.V - T) * S.angle y ≤ S.cost f S.V - S.cost f y := by
  have h₀ := good S.Bp.le S.B1 (hy.trans S.V1.le)
  have hm : S.z * S.angle y ≤ S.V - y := by
    rw [angle,← mul_div_assoc,div_le_iff₀ h₀,mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hy S.Bp.le) 1) (sub_nonneg.mpr hy)
  rw [S.cost_edge eq hy,sq,← mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hm
    (div_nonneg (sub_nonneg.mpr hy) h₀.le)) _

end Site

end
end SPR.N9.Billing

