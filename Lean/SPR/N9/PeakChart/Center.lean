import SPR.N9.PeakChart.Readings

/-!
# The two middle readings in peak coordinates

The third row retains the odd displacement margin. At the fourth row
the two margins multiply and the original moving gain is retained.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

theorem row_u :
    (17 / 12) * (J (u M) * (J (u M) - J (c M)) * (J (l M) - J (u M)) *
      (J (u M) - J (e M))) * (J (z M) - J (u M)) * (D (e M) * D (z M)) <
      (J (u M) - J (r M)) * (J (s M) - J (u M)) * (J (h M) - J (u M)) *
        (J (u M) - J (R M)) * (J (u M) - J (P M)) * (D (I M) * D (η M)) := by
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
  have tu := (uz M).trans tz
  have du := pos q tu
  have de := pos q te
  have dz := pos q tz
  have hh := third_row M
  rw [peak q] at hh
  rw [gap q tu tc,gap q tl tu,gap q tu te,gap q tz tu,gap q tu tr,
    gap q ts tu,gap q th tu,gap q tu tR,gap q tu tP,image]
  field_simp at hh ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

theorem row_v :
    (17 / 12) * due M (v M) *
      ((J (v M) - J (c M)) * (J (l M) - J (v M)) * (J (v M) - J (e M))) *
        (D (e M) * (D (R M) * D (P M))) <
      (J (v M) - J (r M)) * (J (v M) - J (s M)) * (J (h M) - J (v M)) *
        (D (I M) * D (η M)) := by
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
  have tv : v M < T q := (middle M).2.2.trans tz
  have dv := pos q tv
  have de := pos q te
  have hh := fourth_row M
  rw [peak q] at hh
  rw [gap q tv tc,gap q tl tv,gap q tv te,gap q tv tr,gap q tv ts,gap q th tv]
  field_simp at hh ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

end SPR.N9.PeakChart
end
