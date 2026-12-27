import SPR.N9.Quartet.AllSizes

/-!
# Lower bound for the measured gain, before bounding a root distance
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Remainder

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} (K : Remainder P)


theorem divisor :
    K.amount * (L.U L.p * I.b L.p) =
      L.W.eval L.p / (I.b L.p * I.Y L.p) * (L.U L.p * K.C L.p) := by
  have hp := I.corepos L.pp (L.τy.trans L.yp).ne' L.pw.ne
  have hb := I.bp
  unfold amount
  field_simp

theorem gain (R : Roots P) :
    L.W.eval L.p * I.q * (L.p - L.v) ^ 2 * R.loss <
      K.amount * (L.U L.p * I.b L.p) := by
  have hp := mul_pos I.bp (I.corepos L.pp (L.τy.trans L.yp).ne' L.pw.ne)
  rw [K.divisor,div_mul_eq_mul_div,lt_div_iff₀ hp]
  have hh := R.gain K
  unfold Plot.q
  linarith only [mul_lt_mul_of_pos_left hh (L.positive L.pp)]

theorem scaled (R : Roots P) :
    L.W.eval L.p * I.e * I.q ^ 2 * (L.p - L.v) * R.loss <
      K.amount * (1 + L.W.coeff 4) * L.p := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.vp).le
  rw [←I.shift]
  have hs := mul_pos I.ep I.qp
  have he := mul_lt_mul_of_pos_left (Plot.late_U L) (mul_pos K.amount_pos I.bp)
  linarith only [mul_lt_mul_of_pos_right (K.gain R) hs,mul_lt_mul_of_pos_right he hs]

end Remainder

end
end SPR.N9.Quartet

