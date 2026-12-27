import SPR.N8.Shared44.TestPoint

/-!
# The cubic upper bound uses the same sigma as the second charge
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Shape

variable {G : Geometry} (Q : Shape G)

theorem left : G.J₃ Q.σ = (1 + G.J₂) * free G + Q.value := by
  unfold Geometry.J₃ Geometry.P free value Geometry.J₂
  ring

variable [T : Q.Tight]
include T

theorem sign : 0 < G.J₃ Q.σ := by
  rw [Q.left]
  exact add_pos (mul_pos (add_pos zero_lt_one (positive_j G))
    (positive_free G)) Q.positive_value

theorem cubic (A : Q.Readings) :
    9 * G.θ * (1 - 2 * G.t / 3) ^ 5 * (1 + 2 * G.δ / (3 * G.m * G.F)) * (1 + G.J₂) ^ 2 <
      4 * G.J₂ * (G.J₃ Q.σ) ^ 3 := by
  have hp := add_pos zero_lt_one (positive_j G)
  have hh := three (mul_pos hp (positive_free G)) Q.positive_value
  rw [← Q.left] at hh
  have hz := mul_lt_mul_of_pos_right (Q.combined_test A) (sq_pos_of_pos hp)
  unfold gap at hz
  linarith only [hz,mul_le_mul_of_nonneg_left hh (positive_j G).le]

end Shape

end
end SPR.N8.Shared44
