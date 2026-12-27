import SPR.N9.PeakChord.Loss

/-!
# The second low ratio at the third true odd root

The actual maximizing row is strictly beyond k. The odd second
coefficient bounds the displacement of the first pair by less
than half of k − z.
-/

noncomputable section
namespace SPR.N9.PeakChord
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem keep :
    (k M - R M) * (k M - P M) < inverseMax M * k M * (k M - η M) := by
  obtain ⟨p⟩ := Secant.exists_peak M
  have hz := RiseData.zp M
  have hr := ThirdFloor.rate_at (Secant.low M).RH (Secant.low M).HP p.xp
    (Secant.Low.prod p.xp (p.gap.le.trans (Secant.small M _).le) (Secant.low M).hi)
    (ThirdFloor.before_pos p)
  have hv := div_lt_div_of_pos_right ((ηe M).trans ((RootFee.ze M).trans
    (((zl M).trans (lh M)).trans (ThirdFloor.before M)))) hz
  change (k M / z M - R M / z M) * (k M / z M - P M / z M) <
    (k M / z M - j p) * (k M / z M - η M / z M) at hr
  have hh : (k M / z M - R M / z M) * (k M / z M - P M / z M) <
      inverseMax M * (k M / z M) * (k M / z M - η M / z M) := by
    linarith only [hr,mul_lt_mul_of_pos_right (deficit p) (sub_pos.mpr hv)]
  field_simp at hh
  linarith only [hh]

theorem odd_half : 2 * (e M - η M) < k M - z M := by
  have hv := mul_lt_mul_of_pos_right (H M).ik (sub_pos.mpr (odd_cap M))
  have ht := mul_pos (sub_pos.mpr (ηe M)) (sub_pos.mpr ((RootFee.ze M).trans (ig M)))
  have hs := mul_pos (sub_pos.mpr (ig M)) (sub_pos.mpr (RiseData.pk M))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (RiseData.pk M)).le
  linarith only [hv,ht,hs,RiseData.raw_odd M,sq_nonneg (k M - I M)]

theorem price :
    (z M - R M) * (k M - P M) < inverseMax M * z M * (k M - η M) := by
  have hk := (zI M).trans (H M).ik
  have hv := mul_pos (mul_pos (R_pos M) (sub_pos.mpr hk)) (sub_pos.mpr ((Pz M).trans hk))
  apply lt_of_mul_lt_mul_right _ (RiseData.kp M).le
  linarith only [hv,mul_lt_mul_of_pos_right (keep M) (RiseData.zp M)]

theorem third_gap :
    2 * (z M - R M) * (z M - P M) < 3 * inverseMax M * z M * (z M - e M) := by
  have hq := sub_pos.mpr (Pz M)
  have he := sub_pos.mpr (RootFee.ze M)
  have hk := sub_pos.mpr ((zI M).trans (H M).ik)
  have hx : 2 * (z M - P M) * (k M - η M) < 3 * (z M - e M) * (k M - P M) := by
    linarith only [mul_lt_mul_of_pos_left (odd_half M) hq,mul_pos he hq,
      mul_pos (sub_pos.mpr (eP M)) hk]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ((Pz M).trans ((zI M).trans (H M).ik))).le
  linarith only [mul_lt_mul_of_pos_right (price M) hq,
    mul_lt_mul_of_pos_left hx (mul_pos (inv_pos M) (RiseData.zp M))]

end SPR.N9.PeakChord
end
