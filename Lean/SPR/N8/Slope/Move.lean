import SPR.N8.Slope.Record

/-!
# Moving the last pole and increasing the common coefficient bound
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

namespace Record

variable (R : Record)

def terminal := M R.h R.n R.x R.top-R.i-R.cap

theorem increase : R.K + R.k ≤ M R.h R.n R.x R.top - R.i := by
  rw [R.sum]
  unfold M
  linarith only [mul_le_mul_of_nonneg_left R.le_top R.hp.le]

theorem earlier (hk : R.k ≤ R.cap) :
    big R.h R.n R.x * (1 - R.i * R.h + support R.t R.w R.i * R.h ^ 2) ≤
      (1 + R.cap * R.h) * (1 + R.terminal * R.h) * (1 - R.h) := by
  have hc := R.kp.trans_le hk
  refine R.first.trans (mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr R.h1).le)
  unfold terminal
  have hh := add_pos zero_lt_one (mul_pos hc R.hp)
  linarith only [mul_le_mul_of_nonneg_right R.increase (mul_pos R.hp hh).le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hk)
      (sub_pos.mpr (R.capx.trans (R.xn.trans R.nK))).le) (sq_nonneg R.h)]

theorem later (hk : R.k ≤ R.cap) :
    (R.n - R.w) * (R.x - R.w) * price R.t R.w R.i <
      R.w * (R.cap - R.w) * (R.terminal - R.w) * (1 + R.w) := by
  refine R.last.trans_le (mul_le_mul_of_nonneg_right ?_ (add_pos zero_lt_one R.wp).le)
  have hw := sub_pos.mpr (R.wk.trans_le hk)
  unfold terminal
  linarith only [mul_le_mul_of_nonneg_right R.increase (mul_pos R.wp hw).le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hk)
      (sub_pos.mpr (R.capx.trans (R.xn.trans R.nK))).le) R.wp.le]

end Record

end
end SPR.N8.Slope
