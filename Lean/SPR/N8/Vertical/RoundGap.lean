import SPR.N8.Vertical.RoundEnds
import SPR.N8.Vertical.Leads

/-!
# The ordinary even width on the same circle
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

variable {b : ℝ} {t : ℂ} (r : Round P.c P.d F.s b t)

include r

set_option maxHeartbeats 550000 in
-- Combine the four distances, retaining exactly two powers of b²+s².
theorem gap_bound (hb : 0 < b) :
    (b ^ 2 + F.s ^ 2) ^ 4 *
      (P.p * (‖aeval t (Sheets.linear P.r)‖*‖aeval t (Sheets.linear P.c)‖*
        ‖aeval t (Sheets.linear P.d)‖*‖aeval t (Sheets.linear P.j)‖)*‖aeval t P.E‖) ≤
    S.eval P.d * P.weight F 1 0*
      (b * Real.sqrt (b ^ 2 + F.h ^ 2) * (b ^ 2 + F.s ^ 2) ^ 2 * Real.sqrt (b ^ 2 + F.s ^ 2)) := by
  have ht := p.end_radius r
  have he := P.width_norm (r.small P.cp P.cd hb)
  have hr := sub_pos.mpr (P.rc.trans P.cd)
  have hj := sub_pos.mpr P.dj
  have hp := P.pp
  have hx := mul_le_mul ht he (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ P.p*((b^2+F.s^2)*(‖aeval t (Sheets.linear P.c)‖*
      ‖aeval t (Sheets.linear P.d)‖))*(b^2+F.s^2)^2 by positivity)
  refine le_trans (le_of_eq ?_) (le_trans hh (le_of_eq ?_))
  · rw [show (b^2+F.s^2)^4 = (b^2+F.s^2)*(b^2+F.s^2)*(b^2+F.s^2)^2 by ring]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  · rw [r.both hb F.sp,P.price_d,Sheets.rate,← mul_assoc (S.eval P.d),
      mul_div_cancel₀ _ P.pos_d.ne']
    simp only [mul_assoc,mul_left_comm,mul_comm]

end Mapped

end
end SPR.N8.Vertical
