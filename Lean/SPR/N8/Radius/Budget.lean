import SPR.N8.Radius.Read
import SPR.N8.TailPeak.Sharp

/-!
# Reducing the charge budget to a linear bound on the last distance
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

/-- Hypotheses of the sharp curvature tests. -/
structure Budget : Prop where
  positive : 0 < P.V 4
  small : P.e < 3
  high : 2 ≤ P.G
  highOdd : 5 / 2 ≤ P.G
  gap : 2 * P.A ^ 2 * P.charge 4 < (P.G - 2 * P.A) * P.V 4
  chord : (P.G-P.p₀)*P.ℓ < P.G*(P.p₀-1)

theorem slopePos {a e : ℝ} (ha : 4 < a) : 0 < b₁ a e := by
  norm_num [b₁,a₁,w,N]
  linarith only [sq_nonneg (2*e-(a+12)),mul_pos (sub_pos.mpr ha)
    (show 0 < a+12 by linarith)]

variable {P} (B : Budget P)

include B

theorem available :
    a₀ (4 * P.A) (4 * P.e) + 4 * P.ℓ * a₁ (4 * P.A) (4 * P.e) <
    4 * P.G * (v 4 (4 * P.A) (4 * P.e) + 4 * P.ℓ * w 4 (4 * P.e) - 2 * (4 * P.A) ^ 2) := by
  have := B.gap
  unfold V charge at this
  norm_num [a₀,a₁,v,w,N]
  linarith only [this]

theorem income :
    4 * P.ℓ * (b₀ (4 * P.A) (4 * P.e) + 4 * P.ℓ * b₁ (4 * P.A) (4 * P.e)) <
    (4 * P.A + 4 * P.e - 4) * (a₀ (4 * P.A) (4 * P.e) + 4 * P.ℓ * a₁ (4 * P.A) (4 * P.e)) := by
  have h : (4*P.G-4*P.p₀)*(4*P.ℓ) < 4*P.G*(4*P.p₀-4) := by
    linarith only [B.chord]
  let A := a₀ (4*P.A) (4*P.e)+4*P.ℓ*a₁ (4*P.A) (4*P.e)
  have ih : 0 < A := by
    have hv := B.positive
    have hp := mul_pos (zero_lt_one.trans P.Ap) hv
    have hs := mul_pos (sq_pos_of_pos (zero_lt_one.trans P.Ap))
      (show 0 < 3-P.e+P.ℓ by linarith only [B.small,P.ℓp])
    unfold V at hp
    norm_num [A,a₀,a₁,v,w,N]
    linarith only [hp,hs]
  apply lt_of_mul_lt_mul_left _ P.gp'.le
  have hh := mul_lt_mul_of_pos_right (available B) (mul_pos (zero_lt_one.trans P.p₀p)
    P.ℓp)
  unfold A at ih
  norm_num only [b₀,b₁,N,Nat.cast_ofNat]
  have h₁ : P.p₀ = P.A + P.e := by unfold e; ring
  rw [h₁] at h hh
  linarith only [hh,mul_lt_mul_of_pos_right h ih]

end
end SPR.N8.Radius
