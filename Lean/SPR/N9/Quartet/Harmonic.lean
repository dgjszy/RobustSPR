import SPR.N9.Quartet.Distance

/-!
# A strict harmonic bound at the last weak even root
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)

include F

theorem energy :
    I.B L.l ^ 2 * L.S.eval L.l < I.A L.l ^ 2 * L.Q.eval L.l := by
  have hp := F.rise I.Ωl L.lw
  have hh : 0 < L.W.eval L.l * K.C L.l := mul_pos (L.positive L.lp) hp
  have he := K.square L.l
  have h₁ := mul_lt_mul_of_pos_left
    (lt_add_of_pos_right (I.b L.l ^ 2 * I.Y L.l) hh) (sq_pos_of_pos (L.late L.vl))
  rw [←he] at h₁
  unfold Plot.A Plot.B
  rw [I.real]
  change _ ^ 2 * (L.V L.l ^ 2 * I.Y L.l) < _
  linarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos (L.rightV L.yl))]

theorem harmonic : (I.A L.l + I.B L.l) * I.err L.l < I.A L.l * I.B L.l := by
  have h := F.energy
  rw [Frame.S,Frame.Q,L.row,L.row,show L.X₀ L.l = 0 by simp [Frame.X₀],
    zero_mul,zero_add,zero_add] at h
  change _ * (_ * L.H.eval L.l) < _ * (_ * L.H₁.eval L.l) at h
  rw [I.err_eq] at h
  have he : L.H.eval L.l = I.err L.l - I.A L.l := by rw [Plot.err,add_sub_cancel_right]
  rw [he] at h
  have ht : L.T L.l < 0 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos L.lp (sub_pos.mpr (L.cv.trans L.vl)))
      (sub_pos.mpr (L.dj.trans L.jl))) (sub_pos.mpr L.jl)) (sub_neg.mpr L.lz)
  have hz := L.positive L.lp
  rw [I.difference] at hz
  apply lt_of_mul_lt_mul_left _ (mul_pos (neg_pos.mpr ht) hz).le
  linarith only [h]

theorem twice : 2 * I.err L.l < I.A L.l := by
  have hh : 0 < I.err L.l := I.R.right L.yl.le
  have hz := L.positive L.lp
  rw [I.difference] at hz
  apply lt_of_mul_lt_mul_left _ (mul_pos (I.bpos I.Ωl I.lZ) (L.late L.vl)).le
  change I.B L.l * _ < I.B L.l * _
  linarith only [F.harmonic,mul_pos hh hz]

end Shape

end
end SPR.N9.Quartet

