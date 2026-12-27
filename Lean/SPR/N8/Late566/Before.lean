import SPR.N8.Twin.Factor

/-!
# Strict comparison of the residual quadratic before the sixth band
-/

namespace SPR.N8.Late566

noncomputable section

open Twin

namespace PairPrice

variable {L : Pair} {p : ℝ} (h : L.m * p < L.p)
include h

theorem point {x : ℝ} (hx : 0 ≤ x) (hp : x < p) : L.m * x < L.p := by
  rcases le_total L.m 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg hm hx).trans_lt L.pp
  · exact (mul_le_mul_of_nonneg_left hp.le hm).trans_lt h

/-- Numerator of half the derivative after removing the denominator cubed. -/
theorem slope {x : ℝ} (hx : 0 ≤ x) (hp : x < p) :
    0 < (x - L.m) * (p - x) + L.val x := by
  unfold Pair.val quad
  rcases lt_or_ge p L.m with hm | hm
  · have he := L.ray p (hx.trans hp.le)
    unfold quad at he
    linarith only [he, mul_pos (sub_pos.mpr hm) (sub_pos.mpr hp)]
  · linarith only [h, mul_nonneg (sub_nonneg.mpr hm) hx]

theorem compare {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) (hp : y < p) :
    L.val x * (p - y)^2 < L.val y * (p - x)^2 := by
  have ha := slope h hx (hy.trans hp)
  have hb := slope h (hx.trans hy.le) hp
  have hh := mul_pos (sub_pos.mpr hy) (add_pos
    (mul_pos (sub_pos.mpr (hy.trans hp)) hb) (mul_pos (sub_pos.mpr hp) ha))
  unfold Pair.val quad at *
  linarith only [hh]

theorem positive {x : ℝ} (hx : 0 < x) (hp : x < p) : 0 < L.val x := by
  apply pos_of_mul_pos_left _ (sq_nonneg (p - 0))
  exact (mul_nonneg L.pos₀.le (sq_nonneg _)).trans_lt (compare h le_rfl hx hp)

end PairPrice

end
end SPR.N8.Late566
