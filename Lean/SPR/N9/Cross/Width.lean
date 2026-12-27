import SPR.N9.Cross.Cone

/-!
# A simultaneous derivative comparison on both chords of any quartic width
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial

namespace Cone

theorem expand (P : ℝ[X]) (hp : P.natDegree ≤ 4) (v : ℝ) :
    (∀ h w : ℝ, total (h * w) w (P.coeff 0) (P.coeff 1 * v) (P.coeff 2 * v ^ 2)
       (P.coeff 3 * v ^ 3) (P.coeff 4 * v ^ 4) = w ^ 4 * P.eval (v * h)) ∧
    (∀ h w : ℝ, slope (h * w) w (P.coeff 1 * v) (P.coeff 2 * v ^ 2)
       (P.coeff 3 * v ^ 3) (P.coeff 4 * v ^ 4) = w ^ 4 * (v * P.derivative.eval (v * h))) := by
  have dec : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2+
      C (P.coeff 3) * X ^ 3 + C (P.coeff 4) * X ^ 4 := by
    convert P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp) using 1
    simp [Finset.sum_range_succ]
  constructor
  · intro h w
    conv => rhs; rw [dec]
    simp [total]
    ring
  intro h w
  conv => rhs; rw [dec]
  simp [slope,N,derivative_mul,derivative_pow]
  ring

def rate (P : ℝ[X]) (v z : ℝ) := v * P.derivative.eval z / P.eval z

theorem compare {P : ℝ[X]} (hp : P.natDegree ≤ 4) (hw : ∀ i, 0 ≤ P.coeff i)
    {u v x h : ℝ} (hv : 0 < v) (hu : 0 < P.eval u) (hz : 0 < P.eval v)
    (hx : 0 ≤ x) (hh : v * h = u) (he : h * (7 * (1 + x)) = 2 + 7 * x) :
    rate P v v ≤ 4 ∧
    (x / (1 + x)) ^ 2 * (4 - rate P v u) ≤ 4 - rate P v v := by
  obtain ⟨h₁,h₂⟩ := expand P hp v
  have hv₁ := h₁ 1 1
  have hv₂ := h₂ 1 1
  simp only [total,slope,N,Nat.cast_ofNat,one_pow,one_mul,mul_one] at hv₁ hv₂
  have hb := mul_nonneg (hw 1) hv.le
  have hc := mul_nonneg (hw 2) (sq_nonneg v)
  have hd := mul_nonneg (hw 3) (pow_pos hv 3).le
  have hk := mul_nonneg (hw 4) (pow_pos hv 4).le
  have key : 4 * P.coeff 0 + 3 * (P.coeff 1 * v) + 2 * (P.coeff 2 * v ^ 2) + P.coeff 3 * v ^ 3 =
      4 * P.eval v - v * P.derivative.eval v := by linarith only [hv₁,hv₂]
  constructor
  · rw [rate,div_le_iff₀ hz]
    linarith only [key,hw 0,hb,hc,hd]
  have h₃ := certified hx (hw 0) hb hc hd hk
  unfold residual at h₃
  simp only [N,Nat.cast_ofNat,Nat.cast_one,← he,h₁,h₂,hh] at h₃
  rw [key,hv₁] at h₃
  unfold rate
  field_simp
  refine le_of_mul_le_mul_left ?_ (show 0 < (7 * (1 + x)) ^ 4 by positivity)
  linarith only [h₃]

end Cone
end
end SPR.N9.Cross

