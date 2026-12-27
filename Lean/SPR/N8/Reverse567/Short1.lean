import SPR.N8.Reverse567.Signs

/-!
# Positive orthant verification of shortLow, chart 3
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
-- Expand a fixed rational expression after clearing positive factors.
theorem checkShort1 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ shortLow (1 / (1 + x)) (y / (1 + y)) ((5 + 8 * z) / (8 + 8 * z)) := by
  dsimp only [shortLow]
  field_simp
  ring_nf
  positivity

end
end SPR.N8.Reverse567
