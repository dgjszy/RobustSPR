import SPR.N9.Quartet.Debit
import SPR.N9.Quartet.Weights

/-!
# Simultaneous readings of the high coefficient pair
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


def tax := I.loss + I.q * I.j * I.total

def charge := min (I.q * I.j * I.total) (I.tax / (1 + L.W.coeff 4))

theorem total_pos : 0 < I.total := L.pp.trans I.sum_pos

theorem tax_pos : 0 < I.tax :=
  add_pos I.loss_pos (mul_pos (mul_pos I.qp I.jp) I.total_pos)

theorem charge_pos : 0 < I.charge :=
  lt_min (mul_pos (mul_pos I.qp I.jp) I.total_pos) (div_pos I.tax_pos ζp)

theorem charge_le : I.charge ≤ I.q * I.j * I.total := min_le_left ..

theorem fee_le : I.charge * (1 + L.W.coeff 4) < I.q * (1 + 4 * L.v * I.j) :=
  lt_of_le_of_lt ((le_div_iff₀ ζp).mp (min_le_right ..)) I.gap_pos

theorem raised :
    (1 + L.W.coeff 4) * I.loss < I.q * I.j * L.W.coeff 3 + I.tax * L.W.coeff 4 := by
  unfold tax
  linarith only [I.based]

theorem top_pair {t : ℝ} (ht : 0 < t) (hs : t < I.total) :
    I.loss * t ^ 4 < I.q * I.j * I.total * L.W.eval t := by
  have hh := mul_le_mul_of_nonneg_left (L.pieces ht).1 (mul_pos (mul_pos I.qp I.jp) I.total_pos).le
  have he := mul_nonneg (mul_pos (mul_pos I.qp I.jp) (pow_pos ht 3)).le (L.odd.coeff 3)
  linarith only [hh,mul_lt_mul_of_pos_right I.based (pow_pos ht 4),
    mul_le_mul_of_nonneg_left hs.le he]

theorem minimum : I.loss * L.m ^ 4 < I.charge * L.W.eval L.m := by
  rw [charge,min_mul_of_nonneg _ _ (L.positive L.mpos).le]
  have hm := L.mp.trans I.sum_pos
  refine lt_min (I.top_pair L.mpos hm) ?_
  rw [div_mul_eq_mul_div,lt_div_iff₀ ζp]
  have he : I.q * I.j * L.m < I.tax := by
    unfold tax
    linarith only [mul_lt_mul_of_pos_left hm (mul_pos I.qp I.jp),I.loss_pos]
  linarith only [mul_lt_mul_of_pos_right I.raised (pow_pos L.mpos 4),
    mul_le_mul_of_nonneg_right he.le (mul_nonneg (pow_pos L.mpos 3).le (L.odd.coeff 3)),
    mul_le_mul_of_nonneg_left (L.pieces L.mpos).1 I.tax_pos.le]

end Plot

end
end SPR.N9.Quartet

