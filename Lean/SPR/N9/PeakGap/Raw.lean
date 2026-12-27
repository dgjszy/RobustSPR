import SPR.N9.PeakGap.Joint

/-!
# The first retained payment in the physical coordinates of the box
-/

noncomputable section
namespace SPR.N9.PeakGap
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

theorem cross :
    σ q * PeakChart.threshold q =
      ((z M - r M) * (z M - s M) * D (c M) * D (e M) * D (z M)) /
      ((z M - c M) * (z M - e M) * D (r M) * D (s M) * D (R M) * D (P M)) := by
  have tz := PeakChart.zt q
  have ts := (sz M).trans tz
  have tp := (Ps M).trans ts
  have te := (eP M).trans tp
  have tc := (cP M).trans tp
  have tr := (rc M).trans tc
  have dz := PeakChart.pos q tz
  have de := PeakChart.pos q te
  have dc := PeakChart.pos q tc
  have ds := PeakChart.pos q ts
  have dr := PeakChart.pos q tr
  have dp := PeakChart.pos q tp
  have di := PeakChart.pos q (PeakChart.it q)
  have dη := PeakChart.pos q ((ηe M).trans te)
  have dR := PeakChart.pos q ((R_c M).trans tc)
  have hz := sub_pos.mpr (RiseData.cz M)
  have he := sub_pos.mpr ((eP M).trans (Pz M))
  rw [σ,PeakArc.value,PeakChart.low,PeakChart.threshold,PeakChart.factor,
    PeakChart.gap q tz tr,PeakChart.gap q tz ts,PeakChart.gap q tz tc,PeakChart.gap q tz te]
  field_simp

/-- Both the width charge and the outer distance survive. -/
theorem physical (hc : PeakBand.moderate q) :
    (z M - c M) * (z M - e M) * D (r M) * D (R M) * D (P M) *
        ((K M - z M) * D (s M) + (z M - P M - R M) * D (z M)) <
      (z M - r M) * (z M - s M) * D (c M) * D (z M) *
        ((z M - e M) * D (s M) + (K M - z M) * D (e M)) := by
  have tz := PeakChart.zt q
  have ts := (sz M).trans tz
  have tp := (Ps M).trans ts
  have te := (eP M).trans tp
  have tc := (cP M).trans tp
  have tr := (rc M).trans tc
  have dz := PeakChart.pos q tz
  have de := PeakChart.pos q te
  have ds := PeakChart.pos q ts
  have dr := PeakChart.pos q tr
  have dp := PeakChart.pos q tp
  have dR := PeakChart.pos q ((R_c M).trans tc)
  have hz := sub_pos.mpr (RiseData.cz M)
  have he := sub_pos.mpr ((eP M).trans (Pz M))
  have hv := sum_lt q hc
  rw [cross,PeakChart.gap q tz te,totalCost,PeakBand.debit,j] at hv
  field_simp at hv
  linarith only [hv]

end SPR.N9.PeakGap
end
