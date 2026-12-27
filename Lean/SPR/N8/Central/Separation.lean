import SPR.N8.Central.Slope
import SPR.N8.Central.OddOrder
import SPR.N8.Central.Upper
import SPR.N8.Central.Bilinear

/-!
# The strict separation in one orientation

If the late product were no smaller, the two odd readings would force a
long first interval. The price at these coordinates would then violate
the strict upper bound derived from the first pair.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

theorem interval (hs : spread A.toLayout) : A.s - A.b < A.a - A.e := by
  by_contra! hh
  have h₁ := A.slope le_rfl A.sd.le
  rw [mul_div_mul_right _ _ A.sp.ne'] at h₁
  have h₂ := A.odd_order hh
  have h₃ := mul_lt_mul_of_pos_right (A.rise_short hs) (sub_pos.mpr A.es)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr A.su).le]

/-- The late product must be strictly smaller. -/
theorem separation : (A.x - A.d) * (A.y - A.d) < (A.d - A.u) * (A.d - A.v) := by
  by_contra! hs
  have ht := A.lower (A.interval hs).le
  exact (not_lt.mpr ht) ((add_lt_add_of_lt_of_le (A.center_lower hs)
    (mul_le_mul_of_nonneg_left A.mass_lower A.rate_pos.le)).trans A.upper)

end Data

end
end SPR.N8.Central
