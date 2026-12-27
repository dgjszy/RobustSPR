import SPR.N9.Quartet.Scale
import SPR.N9.Quartet.Fraction

/-!
# One source of the gain in both size ranges
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Remainder

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} (K : Remainder P)


def gainRatio := K.amount / I.share

theorem pos_ratio : 0 < K.gainRatio := div_pos K.amount_pos I.share_pos

theorem paid : K.gainRatio * I.share = K.amount := div_mul_cancel₀ _ I.share_pos.ne'

theorem quotient (R : Roots P) :
    L.W.eval L.p * I.q * (L.p - L.v) * R.loss <
      K.gainRatio * L.p ^ 2 * (L.m - L.v) * I.W * I.g₀ := by
  have hp := mul_pos (mul_pos I.share_pos I.ep) I.qp
  apply lt_of_mul_lt_mul_left _ hp.le
  have h₁ := mul_lt_mul_of_pos_right (K.scaled R) I.share_pos
  have h₂ := mul_lt_mul_of_pos_left I.size
    (mul_pos (mul_pos K.pos_ratio L.pp) I.share_pos)
  rw [←K.paid] at h₁
  linarith only [h₁,h₂]

theorem down_ratio (R : Roots P) :
    L.p ^ 2 * I.defect * (L.p - L.v) * R.loss <
      K.gainRatio * (L.m - L.v) * (1 + L.p * I.j) * I.total * I.g₀ := by
  have hh : I.defect < I.loss := lt_add_of_pos_right _ I.load_pos
  have he := (mul_lt_mul_of_pos_right hh (pow_pos L.pp 4)).trans
    (I.top_pair L.pp I.sum_pos)
  rw [←I.total_shift]
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos L.pp).le
  linarith only [mul_lt_mul_of_pos_right he (mul_pos (sub_pos.mpr L.vp) R.chord.cost),
    mul_lt_mul_of_pos_right (K.quotient R) (mul_pos I.jp I.total_pos)]

end Remainder

end
end SPR.N9.Quartet

