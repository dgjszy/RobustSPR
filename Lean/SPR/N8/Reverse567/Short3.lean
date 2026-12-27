import SPR.N8.Reverse567.Signs

/-!
# Positive orthant verification of shortHigh, chart 5
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
-- Expand a fixed rational expression after clearing positive factors.
theorem checkShort3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ shortHigh ((1 + 4 * x) / (1 + x)) (y / (1 + y)) ((3 + 8 * z) / (8 + 8 * z)) := by
  dsimp only [shortHigh]
  field_simp
  ring_nf
  positivity

end
end SPR.N8.Reverse567
