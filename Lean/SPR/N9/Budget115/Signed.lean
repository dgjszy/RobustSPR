import SPR.N9.Budget115.Identity

/-!
# Payment from the true lower and upper leading coefficients
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 Budget115
variable (D : Frame)

theorem high_start : 0 < D.high D.τ :=
  mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (sub_neg.mpr (D.τa.trans D.aρ)) (sub_neg.mpr (D.τb.trans (D.bc.trans D.cπ)))) (sub_neg.mpr (D.τx.trans D.xγ)))
    (sub_neg.mpr (D.τν.trans D.νδ))

theorem high_mid : 0 < D.high D.x :=
  mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos
    (sub_pos.mpr (D.ρη.trans (D.ηb.trans D.bx))) (sub_pos.mpr D.πx)) (sub_neg.mpr D.xγ))
    (sub_neg.mpr (D.xγ.trans (D.γν.trans D.νδ)))

theorem first_credit : D.g < D.correction D.τ := by
  rw [correction,lt_div_iff₀ D.high_start]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg D.pp D.low_τ))

theorem middle_credit : D.correction D.x < D.g := by
  rw [correction,div_lt_iff₀ D.high_mid]
  exact sub_lt_self _ (mul_pos D.pp D.low_x)

def additional :=
  (D.correction D.τ-D.correction D.x)/((D.x-D.τ)*D.correction D.x)

theorem extra_bill (hp : 0 < D.correction D.x) :
    Bill D.τ D.x D.correction D.additional := by
  have ht := sub_pos.mpr D.τx
  refine ⟨D.τx,(div_pos (sub_pos.mpr (D.middle_credit.trans D.first_credit))
    (mul_pos ht hp)).le,hp,le_of_eq ?_⟩
  unfold additional
  field_simp
  ring

end
end SPR.N9.Twelve.Frame
