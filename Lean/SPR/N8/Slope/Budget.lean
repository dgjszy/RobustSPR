import SPR.N8.Slope.Width

/-!
# Adding the two coefficient estimates for the odd width
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

theorem spend : coeff F.h F.t * F.β ≤ F.t * (3 - F.h * F.t) * (F.ν - F.h * F.β) := by
  have ha := mul_nonneg (pos_p (B := B) 1)
    (show 0 ≤ 3-F.h*F.t by linarith only [F.th'])
  have hb := mul_nonneg (pos_p (B := B) 2)
    (show 0 ≤ 3-2*F.h*F.t by linarith only [F.th'])
  unfold coeff β ν
  linarith only [mul_nonneg (sq_nonneg F.t) (add_nonneg ha hb)]

theorem cubic : 2 * F.t * F.β ≤ F.t ^ 2 * F.ν + (3 - 2 * F.h * F.t) * F.d₃ := by
  unfold β ν d₃
  linarith only [mul_nonneg (pow_nonneg F.tp.le 3) (pos_p (B := B) 1)]

theorem balance (hd : delta F.h F.n F.x = F.ν - F.h * F.β)
    (hc : F.d₃ + F.w * F.β < cost F.h F.n F.x F.w) :
    H F.h F.t F.w * F.β ≤ L F.h F.t F.n F.x F.w := by
  unfold H L
  rw [hd]
  linarith only [F.spend,F.cubic,
    mul_lt_mul_of_pos_left hc (show 0 < 3-2*F.h*F.t by linarith only [F.th'])]

end Axis

end
end SPR.N8.Slope
