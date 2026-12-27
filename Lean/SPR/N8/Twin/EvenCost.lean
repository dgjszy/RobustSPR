import SPR.N8.Twin.Parameters

/-!
# Width at k and the two coefficients at infinity

Keep k⁴ in the denominator until after multiplication by the bound
on the subleading term. This avoids any uniform positive lower bound
on the lowest row.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

theorem compress {U V T P K W : ℝ} (ht : 0 < T) (hp : T ≤ P)
    (hk : 0 < K) (hu : K < U) (hv : U ≤ V) (h : P * V ≤ W * T) :
    (K + P) * (U - K) * (V - K) ≤ (K + T) * (W - K) ^ 2 := by
  have h₁ := ht.trans_le hp
  have h₂ := sub_pos.mpr hu
  have h₃ := sub_pos.mpr (hu.trans_le hv)
  have h₄ : P*(V-K) ≤ T*(W-K) := by
    linarith only [h,mul_le_mul_of_nonneg_left hp hk.le]
  have h₅ : (K+P)*T^2 ≤ (K+T)*P^2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hp 2) hk.le,
      mul_le_mul_of_nonneg_left hp (mul_pos h₁ ht).le]
  have h₆ := pow_le_pow_left₀ (mul_pos h₁ h₃).le h₄ 2
  have h₇ := mul_le_mul_of_nonneg_left (sub_le_sub_right hv K)
    (mul_pos (add_pos hk h₁) h₃).le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h₁)
  linarith only [mul_le_mul_of_nonneg_left h₆ (add_pos hk h₁).le,
    mul_le_mul_of_nonneg_right h₅ (sq_nonneg (W-K)),
    mul_le_mul_of_nonneg_left h₇ (sq_nonneg P)]

theorem decay {x k W : ℝ} (hx : 0 < x) (hk : x ≤ k) (hw : 0 < W) :
    (5 * k + W) / k ^ 4 ≤ (5 * x + W) / x ^ 4 := by
  have hp := hx.trans_le hk
  rw [div_le_div_iff₀ (pow_pos hp 4) (pow_pos hx 4)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hk 3) (mul_pos hx hp).le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hk 4) hw.le]

theorem cost_bound {x k W e₃ e₄ U : ℝ} (hx : 0 < x) (hk : x ≤ k) (hw : 0 < W)
    (hp : 0 ≤ e₃) (hu : 0 < U) (he : e₃ * k ^ 3 + e₄ * k ^ 4 < U) :
    e₃ + e₄ * (5 * k + W) < U / x ^ 4 * (5 * x + W) := by
  have ha := hx.trans_le hk
  have hb := mul_pos (pow_pos ha 3) (show 0 < 4*k+W by positivity)
  have hc : e₃+e₄*(5*k+W) < U*((5*k+W)/k^4) := by
    rw [← mul_div_assoc,lt_div_iff₀ (pow_pos ha 4)]
    linarith only [mul_nonneg hp hb.le,mul_lt_mul_of_pos_right he
      (show 0 < 5*k+W by positivity)]
  exact hc.trans_le ((mul_le_mul_of_nonneg_left (decay hx hk hw) hu.le).trans_eq (by ring))

end
end SPR.N8.Twin
