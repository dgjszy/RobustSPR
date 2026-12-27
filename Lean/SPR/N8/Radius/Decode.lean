import SPR.N8.Radius.Payment2
import SPR.N8.Radius.Payment3
import SPR.N8.Radius.Payment4
import SPR.N8.Radius.Early
import SPR.N8.Radius.Quota
import SPR.N8.Radius.Peak

/-!
# Returning from the integer polynomials to the original scale
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

def Bound (i : Fin 5) (d : ℝ) :=
  5 * 4 * P.e * zed (probe P) ^ 4 * P.V (4 - i.val) ≤
  d * 2 * P.A ^ 2 * (probe P + P.ℓ) * zed (probe P) ^ i.val

theorem read {i : Fin 5} (hi : i.val < 3) (d : ℕ)
    (h : 0 ≤ c₀ (4 - i.val) d (4 * P.A) (4 * P.e) +
      (4 * P.ℓ) * c₁ (4 - i.val) d (4 * P.A) (4 * P.e)) : Bound P i d := by
  have hz := zero_lt_one.trans (P.p₀p.trans (later P))
  have hp := sub_pos.mpr (P.p₀p.trans (later P))
  unfold Bound zed
  have h₀ : P.A+2*P.e = probe P := rfl
  fin_cases i <;> norm_num at h ⊢ <;> norm_num at hi
  · norm_num [c₀,c₁,N,v,w] at h
    rw [show 4*P.A+2*(4*P.e) = 4*probe P by rw [← h₀]; ring] at h
    field_simp
    unfold V
    linarith only [h]
  · norm_num [c₀,c₁,N,v,w] at h
    rw [show 4*P.A+2*(4*P.e) = 4*probe P by rw [← h₀]; ring] at h
    field_simp
    unfold V
    linarith only [h]
  · norm_num [c₀,c₁,N,v,w] at h
    rw [show 4*P.A+2*(4*P.e) = 4*probe P by rw [← h₀]; ring] at h
    rw [show ((probe P-1)/probe P)^4 = ((probe P-1)/probe P)^2*((probe P-1)/probe P)^2 by ring,
      ← mul_assoc, mul_assoc (_ * _) (((probe P-1)/probe P)^2),
      mul_comm (((probe P-1)/probe P)^2), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    field_simp
    unfold V
    linarith only [h]

end
end SPR.N8.Radius
