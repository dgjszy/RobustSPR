import SPR.N9.RentDrop.Ratio

/-!
# Eliminating the fifth position without discarding the third root

All lengths in this file are measured from the first contact.
A quadratic completion keeps the ratio P / D in the final penalty.
-/
namespace SPR.N9.ThirdCost
noncomputable section
variable {P R I V k D K μ z : ℝ}

/-- Replacing the genuine second root by V is allowed because k > R. -/
theorem move (hp : 0 < P) (hu : P < I) (hi : I < V) (hk : V < k)
    (he : P * (k + (I - R)) < I * k) :
    P * (V - R) * (1 - (k - V) / k) < V * (V - P) := by
  have hv := hp.trans (hu.trans hi)
  have hb := hv.trans hk
  have ht := hu.trans (hi.trans hk)
  field_simp
  linarith only [mul_lt_mul_of_pos_left he hv,
    mul_pos hv (mul_pos (sub_pos.mpr hi) (sub_pos.mpr ht))]

theorem shift (hr : 0 < R) (hu : R < P) (hi : P < V) (hd : V < D)
    (he : P * (V - R) * (1 - z) < V * (V - P)) :
    (D - R) * (P * (1 - z) + (D - V)) < D * (D - P) := by
  have hh := hu.trans hi
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hh).le
  linarith only [mul_lt_mul_of_pos_left he (sub_pos.mpr (hh.trans hd)),
    mul_pos hr (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hd))]

theorem square (hd : 0 < D) (hk : 0 < K) (hm : 0 < μ)
    (he : K * z ^ 2 < μ * ((D - V) / D)) :
    P * (1 - μ * P / (4 * K * D)) < P * (1 - z) + (D - V) := by
  rw [← mul_div_assoc,lt_div_iff₀ hd] at he
  have hu := sq_nonneg (2 * K * D * z - μ * P)
  field_simp
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [mul_lt_mul_of_pos_left he (mul_pos hk hd),hu]

/-- P is a lower estimate of the true cost after division by the initial mass. -/
theorem cutoff (hr : 0 < R) (hu : R < P) (hi : P < I) (hv : I < V)
    (hf : V < k) (hd : V < D) (hk : 0 < K) (hm : 0 < μ)
    (he : P * (k + (I - R)) < I * k)
    (ht : K * ((k - V) / k) ^ 2 < μ * ((D - V) / D)) :
    (D - R) * (P * (1 - μ * P / (4 * K * D))) < D * (D - P) := by
  have hp := hr.trans hu
  have hh := hi.trans hv
  have hx := square (P := P) (hp.trans (hh.trans hd)) hk hm ht
  exact (mul_lt_mul_of_pos_left hx (sub_pos.mpr (hu.trans (hh.trans hd)))).trans
    (shift hr hu hh hd (move hp hi hv hf he))

end
end SPR.N9.ThirdCost
