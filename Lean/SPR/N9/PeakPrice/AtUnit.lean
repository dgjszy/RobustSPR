import SPR.N9.PeakPrice.Quarter

/-!
# The same second contact also pays the high reading at the unit

Unlike the comparison between ψ at b and the common fee at b, this
retains the high ratio between b and z. This will constrain L directly.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem unit_fee (ht : lifted M) : ψ M (z M) < commonFee M (b M) := by
  have hf := (ig M).trans (gf M)
  have hv := ((ab M).trans (bz M)).le
  exact (below_fee M ht hv hf).trans
    (common_decreasing M (bz M) hf.le).2

theorem unit_charge (ht : lifted M) :
    ψ M (z M) * leftB M (b M) * (p M-b M+(e M-η M)) <
      rightB M (b M) * ψ M (b M) * (V M (b M) * (P M-b M)) := by
  have hb := b_pos M
  have ha := (bR M).trans (Rη M)
  have hg := (bz M).trans ((ig M).trans ((H M).si.trans ((H M).ik.trans (H M).kg)))
  have hd := mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans (H M).gd))
  have hp := ψ_pos M (zl M)
  have hl := (low_step M (bR M)).1.trans (low_step M (bR M)).2
  have hv := ((up_step M ha).1.trans ((up_step M ha).2.trans (triple M hb.le ha)))
  have h₁ := mul_lt_mul_of_pos_right (unit_fee M ht)
    (mul_pos (left_pos M) (mul_pos hl hv))
  have h₂ := mul_lt_mul_of_pos_left (odd_charge M hb.le ha)
    (mul_pos hp (mul_pos (left_pos M) hl))
  have he := second_value M
  have hi := congrArg (fun x : ℝ => rightB M (b M) * ψ M (b M) * x *
    ((g M - b M) * (d M - b M))) (gain_identity M (bz M))
  unfold discountAt at he
  apply lt_of_mul_lt_mul_left _ (mul_pos hl hd).le
  linarith only [h₁,h₂,he,hi]

theorem unit_price (ht : lifted M) :
    ψ M (z M) * (c M-b M) * (z M+e M-R M) <
      (s M-c M) * ψ M (b M) * V M (b M) * (P M-b M) := by
  have hb := b_pos M
  have hz : 0 < z M := (E M).ip
  have hr := sub_pos.mpr (bR M)
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  have h₀ := ψ_pos M ((bz M).trans (zl M))
  have hv := gain_pos M ((bz M).trans (E M).ik)
  have he := unit_charge M ht
  unfold leftB rightB at he
  apply lt_of_mul_lt_mul_left _ (mul_pos hb (mul_pos hr (sub_pos.mpr (bz M)))).le
  linarith only [mul_lt_mul_of_pos_right he hz,
    mul_lt_mul_of_pos_left (keep_odd M)
      (mul_pos (ψ_pos M (zl M)) (mul_pos hb (sub_pos.mpr (bc M)))),
    mul_lt_mul_of_pos_right (early_product M ht)
      (mul_pos (mul_pos (mul_pos hr h₀) hv) hp)]

end SPR.N9.PeakPrice
end
