import SPR.N9.Quartet.FrontPay
import SPR.N9.Quartet.PoleWeight

/-!
# A positive slope deficit forces the second quadratic to start after the contact
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem excess :
    I.defect * L.m ^ 4 < I.charge * (L.U L.m * I.b L.p) * ((I.e - 1) * (1 + I.q)) := by
  have h := I.delta_eq
  rw [delta,r] at h
  have hp := L.late L.vm
  have hb := I.bp
  have h₀ : L.W.eval L.m = I.A L.m + L.U L.m * I.b L.p * ((I.e - 1) * (1 + I.q)) := by
    unfold Zed at h
    field_simp at h
    linarith only [h]
  have hh := I.minimum
  rw [loss,h₀] at hh
  linarith only [hh,I.paid_A]

theorem moved : 1 < I.e := by
  have hs := mul_pos I.charge_pos (mul_pos (L.late L.vm) I.bp)
  have hp := pos_of_mul_pos_right
    ((mul_pos I.defect_pos (pow_pos L.mpos 4)).trans I.excess) hs.le
  exact sub_pos.mp (pos_of_mul_pos_left hp (add_pos zero_lt_one I.qp).le)

theorem growth : L.m ^ 2 * I.defect * I.e < (1 + I.q) * (I.e - 1) := by
  have ht := mul_pos (sub_pos.mpr I.moved) (add_pos zero_lt_one I.qp)
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos L.mpos).le
  linarith only [mul_lt_mul_of_pos_right I.charge_small ht,mul_lt_mul_of_pos_right I.excess I.ep]

end Plot

end
end SPR.N9.Quartet

