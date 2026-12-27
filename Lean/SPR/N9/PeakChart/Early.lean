import SPR.N9.PeakChart.Readings

/-!
# The early charges in peak coordinates

There is exact cancellation at b. The first row retains a positive
correction controlled by the ordinary even width, including at a = 0.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

theorem row_b :
    RiseData.surcharge M * J (b M) * (J (c M) - J (b M)) * (J (l M) - J (b M)) *
      (J (η M) - J (b M)) * (J (I M) - J (b M)) <
      (J (b M) - J (r M)) * (J (s M) - J (b M)) * (J (h M) - J (b M)) *
        (J (R M) - J (b M)) * (J (P M) - J (b M)) := by
  have th := ht q
  have tl := (lh M).trans th
  have ti := it q
  have tz := zt q
  have ts := (sz M).trans tz
  have tP := (Pz M).trans tz
  have tc := (cP M).trans tP
  have tr := (rc M).trans tc
  have tR := (R_z M).trans tz
  have te := (eP M).trans tP
  have to' := (ηe M).trans te
  have dh := pos q th
  have dl := pos q tl
  have di := pos q ti
  have dc := pos q tc
  have dr := pos q tr
  have dR := pos q tR
  have dP := pos q tP
  have ds := pos q ts
  have do' := pos q to'
  have tb := (bc M).trans tc
  have db := pos q tb
  have hh := early_row M
  rw [peak q] at hh
  rw [gap q tc tb,gap q tl tb,gap q to' tb,gap q ti tb,gap q tb tr,
    gap q ts tb,gap q th tb,gap q tR tb,gap q tP tb,image]
  field_simp at hh ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

theorem row_a :
    due M (a M) * ((J (c M) - J (a M)) * (J (l M) - J (a M)) *
      (J (η M) - J (a M)) * (J (I M) - J (a M))) * (D (R M) * D (P M)) <
      (J (r M) - J (a M)) * (J (s M) - J (a M)) * (J (h M) - J (a M)) *
        (J (z M) - J (a M)) * D (z M) := by
  have th := ht q
  have tl := (lh M).trans th
  have ti := it q
  have tz := zt q
  have ts := (sz M).trans tz
  have tP := (Pz M).trans tz
  have tc := (cP M).trans tP
  have tr := (rc M).trans tc
  have tR := (R_z M).trans tz
  have te := (eP M).trans tP
  have to' := (ηe M).trans te
  have dh := pos q th
  have dl := pos q tl
  have di := pos q ti
  have dc := pos q tc
  have dr := pos q tr
  have dR := pos q tR
  have dP := pos q tP
  have ds := pos q ts
  have do' := pos q to'
  have ta := (ar M).trans tr
  have da := pos q ta
  have dz := pos q tz
  have hh := initial M
  rw [peak q] at hh
  rw [gap q tc ta,gap q tl ta,gap q to' ta,gap q ti ta,
    gap q tr ta,gap q ts ta,gap q th ta,gap q tz ta]
  field_simp at hh ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

end SPR.N9.PeakChart
end
