import SPR.N9.Quartet.Joint
import SPR.N9.Quartet.Cheap
import SPR.N9.Quartet.Raised
import SPR.N9.Quartet.Alternative
import SPR.N9.Quartet.Convert

/-!
# All ten scalar inputs are evaluations from the same frame
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open Plot

include F in
theorem scalar : Nonempty Model := by
  have hp : L.p = L.m + 1 := L.step
  have hd : 2 - L.K = L.degreeMean := by unfold Frame.K; ring
  have he : I.cost = 2 * I.q - I.defect := by unfold defect; ring
  have hr := I.restore
  have ht := I.delta_eq
  have hm := L.mpos
  have ha := I.cost_pos
  have hs := div_pos hm L.pp
  refine ⟨⟨L.m,L.p,L.K,I.q,I.defect,I.e - 1,I.share,K.amount,K.gainRatio,I.cost,
    hm,hp,L.balance.1,L.balance.2,I.defect_pos,I.d_small,sub_pos.mpr I.moved,
    I.share_pos,I.share_lt,K.pos_ratio,K.paid,he,?_,?_,K.cheap,K.sharp_ratio,?_,?_,?_,?_⟩⟩
  · rw [add_sub_cancel]
    exact I.growth
  · rw [hd]
    exact I.defect_bound
  · rw [add_sub_cancel]
    exact K.joint
  · apply lt_of_mul_lt_mul_left _ hs.le
    rw [Scalar.as_value hm hp ha hr ht,←mul_assoc]
    have h := F.raw
    unfold Scalar.budget Scalar.cost
    simpa only [Plot.price] using h
  · apply lt_of_mul_lt_mul_left _ hs.le
    rw [←mul_assoc]
    exact F.alternative.trans (Scalar.as_loose hm hp ha hr ht I.share_pos I.share_lt)
  intro h
  have hf : funded I K.amount := by
    left
    have heq : L.m / L.p + 1 / L.p = 1 := by
      have h₀ := L.pp
      field_simp
      linarith only [hp]
    linarith only [h,heq,he]
  refine ⟨(F.cap le_rfl hf).positive L.pp hp L.pl L.balance.1,?_⟩
  rw [←Scalar.as_phi hm hp ha hr ht he]
  exact F.necessary K.amount_pos.le le_rfl hf

end Shape

end
end SPR.N9.Quartet

