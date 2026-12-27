import SPR.N8.Reverse567.Signs

/-!
# Positive orthant verification of longHigh, chart 1
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
-- Expand a fixed rational expression after clearing positive factors.
theorem checkLong1 {x D : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ D) :
    0 ≤ longHigh (3 * x / (1 + x)) D := by
  dsimp only [longHigh]
  field_simp
  rw [zero_mul]
  apply nonneg_of_mul_nonneg_right _ (show 0 < (1+x)^3*(1+D)^6 by positivity)
  ring_nf
  positivity

end
end SPR.N8.Reverse567
