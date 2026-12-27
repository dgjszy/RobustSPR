import SPR.N9.PeakBand.High

/-!
# Returning both early estimates to the same peak row

This step discards the even residual and the odd surcharge only
after checking their signs in the original physical coordinates.
-/

noncomputable section
namespace SPR.N9.PeakBand
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

def small : Prop := J (h M) - J (z M) ≤ (17 / 12) * (J (l M) - J (z M))

theorem shift (hc : small q) {t : ℝ} (ht : t < z M) :
    J (h M) - J t < (17 / 12) * (J (l M) - J t) := by
  unfold small at hc
  linarith only [hc,PeakChart.strict q ht (PeakChart.zt q)]

theorem at_a_at {Q : ℝ}
    (hc : J (h M) - J (a M) < Q * (J (l M) - J (a M))) :
    (J (c M) - J (a M)) * (J (η M) - J (a M)) * (J (I M) - J (a M)) <
    (J (r M) - J (a M)) * (J (s M) - J (a M)) * (J (z M) - J (a M)) * Q := by
  have tz := PeakChart.zt q
  have az := (ab M).trans (bz M)
  have sa := (ab M).trans (b_s M)
  have as' := sub_pos.mpr (PeakChart.strict q sa ((sz M).trans tz))
  have ra := sub_pos.mpr (PeakChart.strict q (ar M)
    (((rb M).trans (bz M)).trans tz))
  have ca := sub_pos.mpr (PeakChart.strict q ((ab M).trans (bc M))
    ((RiseData.cz M).trans tz))
  have la := sub_pos.mpr (PeakChart.strict q (az.trans (zl M))
    ((lh M).trans (PeakChart.ht q)))
  have ea := sub_pos.mpr (PeakChart.strict q ((ab M).trans ((bR M).trans (Rη M)))
    (((ηe M).trans ((eP M).trans (Pz M))).trans tz))
  have ia := sub_pos.mpr (PeakChart.strict q (az.trans (zI M)) (PeakChart.it q))
  have za := sub_pos.mpr (PeakChart.strict q az tz)
  have dz := PeakChart.pos q tz
  have hd : D (z M) < PeakChart.due M (a M) * (D (R M) * D (P M)) :=
    (PeakChart.even q).trans (lt_mul_of_one_lt_left (dz.trans (PeakChart.even q))
      (PeakChart.due_pos M az))
  apply lt_of_mul_lt_mul_right _ (mul_pos la dz).le
  linarith only [PeakChart.row_a q,
    mul_lt_mul_of_pos_left hd (mul_pos (mul_pos (mul_pos ca la) ea) ia),
    mul_lt_mul_of_pos_left hc (mul_pos (mul_pos (mul_pos ra as') za) dz)]

theorem at_a (hc : small q) :
    (J (c M) - J (a M)) * (J (η M) - J (a M)) * (J (I M) - J (a M)) <
    (J (r M) - J (a M)) * (J (s M) - J (a M)) * (J (z M) - J (a M)) * (17 / 12) := by
  exact at_a_at q (shift q hc ((ab M).trans (bz M)))

theorem surcharge (M : Face) : 1 < RiseData.surcharge M := by
  have hp : 0 < 1 - RiseData.chi M := sub_pos.mpr (H M).scale.flip.χu
  have hz := RiseData.zp M
  have hi := RiseData.ip M
  have hn := RiseData.dp M
  have h₀ : 0 < 1 - P M / z M := sub_pos.mpr ((div_lt_one hz).mpr (Pz M))
  exact lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos hp (div_pos hz hi))
    (add_pos h₀ (by positivity))) (by norm_num))

theorem at_b_at {Q : ℝ}
    (hc : J (h M) - J (b M) < Q * (J (l M) - J (b M))) :
    J (b M) * (J (c M) - J (b M)) * (J (η M) - J (b M)) * (J (I M) - J (b M)) <
    (J (b M) - J (r M)) * (J (s M) - J (b M)) * (J (R M) - J (b M)) *
      (J (P M) - J (b M)) * Q := by
  have tz := PeakChart.zt q
  have tp := (Pz M).trans tz
  have bp : 0 < J (b M) := div_pos (b_pos M) (PeakChart.pos q ((bz M).trans tz))
  have cb := sub_pos.mpr (PeakChart.strict q (bc M) ((cP M).trans tp))
  have lb := sub_pos.mpr (PeakChart.strict q ((bz M).trans (zl M))
    ((lh M).trans (PeakChart.ht q)))
  have eb := sub_pos.mpr (PeakChart.strict q ((bR M).trans (Rη M))
    (((ηe M).trans (eP M)).trans tp))
  have ib := sub_pos.mpr (PeakChart.strict q ((bz M).trans (zI M)) (PeakChart.it q))
  have br := sub_pos.mpr (PeakChart.strict q (rb M) ((bz M).trans tz))
  have sb := sub_pos.mpr (PeakChart.strict q (b_s M) ((sz M).trans tz))
  have rb' := sub_pos.mpr (PeakChart.strict q (bR M) ((R_z M).trans tz))
  have pb := sub_pos.mpr (PeakChart.strict q ((bR M).trans (E M).rs) tp)
  apply lt_of_mul_lt_mul_right _ lb.le
  linarith only [PeakChart.row_b q,
    mul_lt_mul_of_pos_right (surcharge M) (mul_pos (mul_pos (mul_pos (mul_pos bp cb) lb) eb) ib),
    mul_lt_mul_of_pos_left hc (mul_pos (mul_pos (mul_pos br sb) rb') pb)]

theorem at_b (hc : small q) :
    J (b M) * (J (c M) - J (b M)) * (J (η M) - J (b M)) * (J (I M) - J (b M)) <
    (J (b M) - J (r M)) * (J (s M) - J (b M)) * (J (R M) - J (b M)) *
      (J (P M) - J (b M)) * (17 / 12) := by
  exact at_b_at q (shift q hc (bz M))

end SPR.N9.PeakBand
end
