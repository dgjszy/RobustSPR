import SPR.N8.Vertical.Leads
import SPR.N8.Vertical.LogEstimate

/-!
# The pole derivative inequality supplied to the scalar tests
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem early (h : Early P.toLayout Q) (hm : P.b < P.M.m)
    (hs : P.q * Vertical.upper P.toLayout P.s < P.D.eval P.s)
    (hh : P.q * Vertical.upper P.toLayout P.h < P.D.eval P.h) :
    F.A * F.B * (p.data h hs hh).slope ≤ F.O ^ 2 * (p.data h hs hh).price := by
  apply (p.data h hs hh).derivative (p.far hm)
  have ht := p.tail.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.head h hm) F.hp.le)
      (pow_nonneg F.sp.le 5)) (sq_nonneg F.O))
  rw [← p.last] at ht
  exact ht

end Mapped

end
end SPR.N8.Vertical
