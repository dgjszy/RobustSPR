import SPR.N9.RiseData.Actual

/-!
# A nonzero surcharge at the actual second row

Keep the odd factor in the projected fee. The upper bound on its
denominator comes from the original odd width at the same b.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

def surcharge := 1 + (1 - chi M) * (z M / I M) * (1 - P M / z M + 2 * delta M) / 2

theorem price_eq :
    rateH M (b M) * ((k M - b M) * (n M - b M)) =
      (g M - b M) * (d M - b M) := by
  have ht := Middle.ratio M (bz M)
  have hk := kp M
  have hn : 0 < n M := (H M).np
  change rateH M (b M) * (1 - k M / n M * (b M / k M)) * (k M - b M) =
    (g M - b M) * (d M - b M) / n M at ht
  field_simp at ht
  linarith only [ht]

theorem rate_bound :
    rateH M (b M) * (z M - P M + 2 * (e M - η M)) < I M := by
  have ht := odd_charge M (b_pos M).le ((bR M).trans (Rη M))
  rw [← price_eq,lower] at ht
  have hk := Middle.small M (bz M)
  have hn := hk.trans ((H M).kg.trans ((H M).gd.trans (H M).dn))
  have hh : rateH M (b M) * (p M - b M + (e M - η M)) < I M - b M := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)).le
    linarith only [ht]
  have hg : z M - P M + 2 * (e M - η M) < p M - b M + (e M - η M) := by
    linarith only [ig M,eP M,bR M,Rη M]
  exact ((mul_lt_mul_of_pos_left hg (price_pos M (b_pos M).le (bz M))).trans hh).trans
    (sub_lt_self _ (b_pos M))

theorem extra_bound : (1 - chi M) / 2 < extra M (b M) := by
  let S := (H M).scale.flip
  have he : b M / k M < 1 := (div_lt_one (kp M)).mpr (Middle.small M (bz M))
  have hd : 1 < 1 + (S.p - 1) / (1 - b M / k M) :=
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr (H M).valid.reflect.p1) (sub_pos.mpr he))
  apply lt_trans _ ((H M).valid.reflect.bonus_bound he)
  exact div_lt_div_of_pos_right
    (sub_lt_sub_left (div_lt_self S.χp hd) _) (by norm_num)

theorem fee_lower : inverseMax M * surcharge M < fee M (b M) := by
  have hp := price_pos M (b_pos M).le (bz M)
  have hh : rateH M (b M) * ((z M / I M) * (1 - P M / z M + 2 * delta M)) < 1 := by
    have hi := ip M
    have hz := zp M
    rw [delta]
    field_simp
    linarith only [rate_bound M]
  have hc : chi M < 1 := (H M).scale.flip.χu
  rw [fee,surcharge]
  apply mul_lt_mul_of_pos_left _ (inv_pos M)
  rw [lt_div_iff₀ hp]
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr hc),extra_bound M]

end SPR.N9.RiseData
end
