import SPR.N9.ArcRadius.Triple
import SPR.N9.ArcRise.Transfer
import SPR.N9.TerminalGap.Price

/-!
# A sharper floor on the same residual quadratic
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial
variable (M : Layout) {b t : ℝ}

/-- A root-distance test with no unknown contact, true amplitude, or fitted slope. -/
def radiusTest (b : ℝ) :=
  b ^ 3 ≤ M.lengthJ * (M.lengthH * M.lengthM) ∧
    b ^ 2 * ((M.headGap + M.lengthJ) * (M.headGap - M.lengthH) * (M.headGap - M.lengthM)) ≤
      (M.headGap + b) ^ 2 * (M.headGap * b ^ 2 + M.lengthJ * (M.lengthH * M.lengthM))

theorem radius_product (hb : 0 < b) (he : M.radiusTest b) :
    b ^ 2 < (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7) := by
  by_contra! ht
  have h := M.terminal_readings
  exact he.2.not_gt (ArcRadius.strict h.left (h.left.trans h.step) M.headGap_pos
    M.joint_price hb ht he.1)

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L)
include H

/-- All evaluations of the residual from the second to the third late weak root
share the same radius. Equality is allowed in both parts of the input test. -/
theorem cubic_floor (hb : 0 < b) (he : M.radiusTest b)
    (hs : M.D.w 4 ≤ t) (ht : t ≤ M.D.w 7) :
    L.coeff 2 * (M.D.w 7 - t + b) ^ 2 < L.eval t :=
  H.cost hs ht (M.radius_product hb he)

end Tail
end
end SPR.N9.FreePin.Layout
