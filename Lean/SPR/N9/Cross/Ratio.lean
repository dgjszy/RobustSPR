import SPR.N9.Cross.Width

/-!
# Quartic mean bounds used in the secant elimination
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial

namespace Cone

theorem limit {P : ℝ[X]} (hp : P.natDegree ≤ 4) (hw : ∀ i, 0 ≤ P.coeff i)
    {v : ℝ} (hv : 0 < v) (hz : 0 < P.eval v) : rate P v v ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := expand P hp v
  have hv₁ := h₁ 1 1
  have hv₂ := h₂ 1 1
  simp only [total,slope,N,Nat.cast_ofNat,one_pow,one_mul,mul_one] at hv₁ hv₂
  rw [rate,div_le_iff₀ hz]
  linarith only [hv₁,hv₂,hw 0,mul_nonneg (hw 1) hv.le,mul_nonneg (hw 2) (sq_nonneg v),
    mul_nonneg (hw 3) (pow_pos hv 3).le]

theorem weighted {P : ℝ[X]} (hp : P.natDegree ≤ 4) (hw : ∀ i, 0 ≤ P.coeff i)
    {u v T k : ℝ} (hv : 0 < v) (hu : 0 < P.eval u) (hz : 0 < P.eval v)
    (ht : 0 < T) (he : v * (1 - T) = u) (hk : 7 ≤ 5 * k) (hd : T * k < 1) :
    rate P v v - (1 - T * k) ^ 2 * rate P v u ≤ 4 * (1 - (1 - T * k) ^ 2) := by
  have ht₁ : 7 * T < 5 := by linarith only [mul_le_mul_of_nonneg_left hk ht.le,hd]
  let x := (5 - 7 * T) / (7 * T)
  have hx : 0 ≤ x := div_nonneg (by linarith only [ht₁]) (by positivity)
  have ha : (1 - T) * (7 * (1 + x)) = 2 + 7 * x := by unfold x; field_simp; ring
  obtain ⟨h₁,h₂⟩ := compare hp hw hv hu hz hx he ha
  have hc : 1 - T * k ≤ x / (1 + x) := by
    rw [show x / (1 + x) = (5 - 7 * T) / 5 by unfold x; field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_left hk ht.le]
  by_cases h : 0 ≤ 4 - rate P v u
  · have hc₂ := pow_le_pow_left₀ (sub_nonneg.mpr hd.le) hc 2
    linarith only [h₂,mul_le_mul_of_nonneg_right hc₂ h]
  linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg (1 - T * k)) (le_of_not_ge h)]

end Cone
end
end SPR.N9.Cross

