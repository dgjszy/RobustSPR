import SPR.N9.PeakBand.Forced

/-!
# Matching the full third-row price against the two low rows

Retain the odd correction to the third threshold. The even root sum
forces the square of the first even denominator to exceed the reference
denominator. This pays for the change of coordinates on the odd gap.
-/

noncomputable section
namespace SPR.N9.PeakBand
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

theorem displacement_cost :
    12 * PeakChart.threshold q * J (R M) * (J (z M) + J (e M) - J (R M)) <
      17 * (J (η M) * J (I M)) := by
  have tz := PeakChart.zt q
  have te := (eP M).trans ((Pz M).trans tz)
  have tr := ((Rη M).trans (ηe M)).trans te
  have de := PeakChart.pos q te
  have dr := PeakChart.pos q tr
  have dz := PeakChart.pos q tz
  have di := PeakChart.pos q (PeakChart.it q)
  have do' := PeakChart.pos q ((ηe M).trans te)
  have er := (Rη M).trans (ηe M)
  have ds : D (z M) < D (R M) * D (R M) :=
    (PeakChart.even q).trans (mul_lt_mul_of_pos_left (PeakChart.anti q (E M).rs) dr)
  have ha : z M * D (e M) * D (R M) + (e M - R M) * D (z M) <
      (z M + e M - R M) * D (R M) ^ 2 := by
    linarith only [mul_lt_mul_of_pos_left (PeakChart.anti q er) (mul_pos (RiseData.zp M) dr),
      mul_lt_mul_of_pos_left ds (sub_pos.mpr er)]
  have hb : R M * (z M + e M - R M) < η M * I M := by
    have hw : e M - η M < I M - z M := by linarith only [odd_cap M,ig M]
    linarith only [mul_lt_mul_of_pos_left hw (R_pos M),
      mul_pos (sub_pos.mpr (Rη M)) (sub_pos.mpr ((R_z M).trans (zI M)))]
  rw [add_sub_assoc,PeakChart.gap q te tr,PeakChart.threshold]
  unfold image
  field_simp
  linarith only [mul_lt_mul_of_pos_left ha (R_pos M),
    mul_lt_mul_of_pos_right hb (sq_pos_of_pos dr)]

end SPR.N9.PeakBand
end
