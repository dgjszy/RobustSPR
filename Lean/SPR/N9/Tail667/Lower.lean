import SPR.N9.End667.Price

/-!
# Eliminating the horizon by two linear bounds
-/
namespace SPR.N9.LastSeven.Scalar
noncomputable section

open LastSeven.Face
variable {O A B U V S P X R T C J K D I : ℝ}

/-- X = 1 + τ, S = n' − 1, O = horizon − n'. -/
theorem height {G : ℝ} (hx : 0 < X) (hs : 0 < S) (ho : 0 < O)
    (h₁ : 3/4*(O+S)/(O+S+X) < G)
    (h₂ : (O+S)*(S+X)/((O+S+X)*O) < G) :
    3/7*X + 3/4*S < G*(S+X) := by
  have hh := add_pos (add_pos ho hs) hx
  rcases le_total (4*(S+X)) (3*O) with h|h
  · apply lt_of_mul_lt_mul_right _ hh.le
    rw [div_lt_iff₀ hh] at h₁
    linarith only [mul_lt_mul_of_pos_right h₁ (add_pos hs hx),
      mul_le_mul_of_nonneg_right h hx.le]
  apply lt_of_mul_lt_mul_right _ (mul_pos hh ho).le
  rw [div_lt_iff₀ (mul_pos hh ho)] at h₂
  have hk := sub_nonneg.mpr h
  linarith only [mul_lt_mul_of_pos_right h₂ (add_pos hs hx),
    mul_nonneg hk (mul_pos ho hx).le,mul_nonneg hk (mul_pos ho hs).le,
    mul_nonneg hk (mul_pos hx hs).le,mul_nonneg hk (sq_nonneg S)]

theorem height_full (ha : 0 < A) (hx : 1 < X) (hz : A < 1)
    (hv : 0 < V) (hs : V < S) (ho : 0 < O)
    (h₁ : 3/4*(O+S)/(O+S+X) < A*(V+X)*S/((X-A)*V*(S+X)))
    (h₂ : (O+S)*(S+X)/((O+S+X)*O) < A*(V+X)*S/((X-A)*V*(S+X))) :
    (3/7+3/4*S)*V*(1-A) < A*S*(1+V) := by
  have ht := hv.trans hs
  have hp := zero_lt_one.trans hx
  have he := height hp ht ho h₁ h₂
  have hw := mul_pos (sub_pos.mpr (hz.trans hx)) hv
  rw [div_mul_eq_mul_div _ _ (S+X),lt_div_iff₀ (mul_pos hw (add_pos ht hp))] at he
  rw [← mul_assoc _ ((X-A)*V) (S+X)] at he
  have he := lt_of_mul_lt_mul_right he (add_pos ht hp).le
  have h₄ := mul_pos (mul_pos (mul_pos (sub_pos.mpr hx) hv) (add_pos hv ha))
    (show 0 < 3/7+3/4*S by positivity)
  have h₅ := mul_pos (mul_pos (mul_pos (sub_pos.mpr hx) hv) (sub_pos.mpr (hz.trans hx)))
    (by positivity : 0 < 1+V)
  apply lt_of_mul_lt_mul_left _ (add_pos hv hp).le
  linarith only [mul_lt_mul_of_pos_right he (by positivity : 0 < 1+V),h₄,h₅]

end
end SPR.N9.LastSeven.Scalar
