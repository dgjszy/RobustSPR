import SPR.N9.Single.Rates
import SPR.N9.Interval.End

/-!
# Both terms have a common ceiling on their logarithmic derivatives
-/
namespace SPR.N9.Single
noncomputable section

open SPR.N8
open Polynomial Five Middle Fourth

namespace Contact

variable (C : Contact)

def ceiling := 4 / C.p + 1 / (C.p - C.c) + 1 / (C.p - C.d) + 1 / (C.p - C.j)

theorem a_le : C.aRate ≤ C.ceiling := by
  unfold aRate ceiling
  linear_combination SPR.N9.Interval.cap C.dw C.ppos

private theorem inv {t a b : ℝ} (hab : a < b) (ht : b < t) :
    1 / (t - a) < 1 / (t - b) :=
  one_div_lt_one_div_of_lt (sub_pos.mpr ht) (sub_lt_sub_left hab _)

theorem b_le : C.bRate ≤ C.ceiling := by
  have hl : 1 / (C.p - C.l) < 0 := one_div_neg.mpr (sub_neg.mpr C.pl)
  unfold bRate ceiling
  linear_combination SPR.N9.Interval.cap C.ew C.ppos + hl + inv (C.ra.trans C.ac) C.cp +
    inv (C.su.trans (C.uv.trans C.vd)) (C.dj.trans C.jp) + inv C.hj C.jp

theorem slope_le_ceiling : C.sRate ≤ C.ceiling := by
  have he : C.S C.L C.p + C.A C.p + C.B C.p = 0 := C.zero
  apply le_of_mul_le_mul_left _ C.pos
  linarith only [C.stationary, congrArg (fun t => t * C.ceiling) he,
    mul_le_mul_of_nonpos_left C.a_le C.costA.le,
    mul_le_mul_of_nonpos_left C.b_le C.costB.le]

theorem main :
    2 * (1 / (C.p - C.y)) + 2 * (1 / (C.p - C.x)) -
      1 / (C.p - C.d) - 1 / (C.p - C.c) < 1 / (C.p - C.j) := by
  have h := C.slope_le_ceiling
  have hh : 1 / C.p < 1 / (C.p - C.τ) :=
    one_div_lt_one_div_of_lt (sub_pos.mpr (C.τr.trans C.rp)) (sub_lt_self _ C.τp)
  unfold sRate ceiling at h
  linear_combination 2 * hh + h + C.growth

theorem near : C.p < 2 * C.j - C.y := by
  have he : 2 / (C.p - C.y) < 1 / (C.p - C.j) := by
    linear_combination C.main + inv C.dx C.xp + inv C.cx C.xp
  rw [div_lt_div_iff₀ (sub_pos.mpr C.yp) (sub_pos.mpr C.jp)] at he
  linarith only [he]

end Contact

end
end SPR.N9.Single
