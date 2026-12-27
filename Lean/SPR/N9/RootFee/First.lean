import SPR.N9.RootFee.Base

/-!
# The odd surcharge at the first contact

The lower estimate uses the same fee as at b. Its proof also applies
at a = 0. In particular there is no division by the first position.
-/

noncomputable section
namespace SPR.N9.RootFee
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem rate_bound :
    rateH M (a M) * (z M - P M + 2 * (e M - η M)) < I M := by
  have hb := (ab M).trans (bR M)
  have hz := (ab M).trans (bz M)
  have hk := Middle.small M hz
  have hn := hk.trans ((H M).kg.trans ((H M).gd.trans (H M).dn))
  have hp := price_pos M M.init hz
  have ht := odd_charge M M.init (hb.trans (Rη M))
  have he : rateH M (a M) * ((k M - a M) * (n M - a M)) =
      (g M - a M) * (d M - a M) := by
    have h₁ := Middle.ratio M hz
    have h₂ := RiseData.kp M
    have h₃ : 0 < n M := (H M).np
    change rateH M (a M) * (1 - k M / n M * (a M / k M)) * (k M - a M) =
      (g M - a M) * (d M - a M) / n M at h₁
    field_simp at h₁
    linarith only [h₁]
  rw [← he,lower] at ht
  have hh : rateH M (a M) * (p M - a M + (e M - η M)) < I M - a M := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)).le
    linarith only [ht]
  have hg : z M - P M + 2 * (e M - η M) < p M - a M + (e M - η M) := by
    linarith only [ig M,eP M,hb,Rη M]
  exact ((mul_lt_mul_of_pos_left hg hp).trans hh).trans_le (sub_le_self _ M.init)

theorem lower_price : inverseMax M * RiseData.surcharge M < Chord9.Free.fee M (a M) := by
  have hz := (ab M).trans (bz M)
  have hp := price_pos M M.init hz
  have hx : (1 - RiseData.chi M) / 2 < extra M (a M) := by
    let S := (H M).scale.flip
    have he := (div_lt_one (RiseData.kp M)).mpr (Middle.small M hz)
    have hd : 1 < 1 + (S.p - 1) / (1 - a M / k M) :=
      lt_add_of_pos_right _ (div_pos (sub_pos.mpr (H M).valid.reflect.p1) (sub_pos.mpr he))
    apply lt_trans _ ((H M).valid.reflect.bonus_bound he)
    exact div_lt_div_of_pos_right
      (sub_lt_sub_left (div_lt_self S.χp hd) _) (by norm_num)
  have hh : rateH M (a M) * ((z M / I M) * (1 - P M / z M + 2 * RiseData.delta M)) < 1 := by
    have hi := RiseData.ip M
    have hz' := RiseData.zp M
    rw [RiseData.delta]
    field_simp
    linarith only [rate_bound M]
  have hc : RiseData.chi M < 1 := (H M).scale.flip.χu
  rw [Chord9.Free.fee,RiseData.surcharge]
  apply mul_lt_mul_of_pos_left _ (inv_pos M)
  rw [lt_div_iff₀ hp]
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr hc),hx]

theorem initial :
    inverseMax M * RiseData.surcharge M *
      ((c M - a M) * (l M - a M) * (η M - a M) * (I M - a M)) <
      (r M - a M) * (s M - a M) * (h M - a M) * (z M - a M) := by
  have ha := (ab M).trans (bz M)
  have hx := mul_pos (mul_pos (mul_pos (sub_pos.mpr ((ab M).trans (bc M)))
    (sub_pos.mpr (ha.trans (zl M)))) (sub_pos.mpr ((ab M).trans ((bR M).trans (Rη M)))))
    (sub_pos.mpr (ha.trans (zI M)))
  have hp := mul_pos (inv_pos M) (zero_lt_one.trans (PeakBand.surcharge M))
  apply lt_trans (mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right hp (PeakChart.due_pos M ha)) hx)
  apply PeakChart.cancel M M.init ha hp (lower_price M) hx
  simpa only [core,atA,mul_comm,mul_left_comm,mul_assoc] using pay_a M

end SPR.N9.RootFee
end
