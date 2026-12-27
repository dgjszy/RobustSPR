import SPR.General.Success.Adjacent

/-!
# The square identity for both odd endpoints
-/

namespace SPR.N4.Proper

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound
open scoped Topology

variable {K : RawBox 4} {a b : ℝ[X]}

/-- The two signs of the linear numerator select two different perfect squares. -/
theorem square {E O A u v l h g t : ℝ} (hA : 0 < A) (hl : 0 < l) (hh : 0 < h)
    (he : E ≤ A * (t - u) * (t - v) - g)
    (ho : h * (u - t) ≤ O) (hp : O ≤ l * (v - t)) :
    h * l * g ≤ A * (h * u + l * v - (h + l) * t) * O - h * l * E := by
  have hb := mul_le_mul_of_nonneg_left he (mul_pos hh hl).le
  rcases le_total 0 (A * (h * u + l * v - (h + l) * t)) with ht | ht
  · have h₁ := mul_le_mul_of_nonneg_left ho ht
    have h₂ := mul_nonneg hA.le (sq_nonneg (h * (t - u)))
    linarith only [hb,h₁,h₂]
  have h₁ := mul_le_mul_of_nonpos_left hp ht
  have h₂ := mul_nonneg hA.le (sq_nonneg (l * (t - v)))
  linarith only [hb,h₁,h₂]

/-- Physical numerator with a free positive constant. -/
def cubic (A u v l h e : ℝ) : ℝ[X] :=
  C e + C (A * (h * u + l * v)) * X + C (h * l) * X^2 + C (A * (h + l)) * X^3

theorem degree {A u v l h e : ℝ} (hA : 0 < A) (hl : 0 < l) (hh : 0 < h) :
    (cubic A u v l h e).natDegree = 3 := by
  unfold cubic
  compute_degree!
  exact ⟨hA.ne', (add_pos hh hl).ne'⟩

theorem pairing {A u v l h e : ℝ} (ha : a.natDegree = 4)
    (hb : (cubic A u v l h e).natDegree = 3) (w : ℝ) :
    Segment.pairing a (cubic A u v l h e) w =
      let t := w^2
      let E := a.coeff 0 - a.coeff 2 * t + a.coeff 4 * t^2
      let O := a.coeff 1 - a.coeff 3 * t
      e * E + t * (A * (h * u + l * v - (h + l) * t) * O - h * l * E) := by
  have h₅ : a.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₆ : a.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₇ : a.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₈ : a.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [pairing_sum ha.le (hb.trans_le (by decide : 3 ≤ 4))]
  simp only [Finset.sum_range_succ,pairingCoeff_sum,cubic,coeff_add,coeff_C_mul]
  norm_num [h₅,h₆,h₇,h₈,coeff_X,coeff_X_pow]
  ring

end
end SPR.N4.Proper
