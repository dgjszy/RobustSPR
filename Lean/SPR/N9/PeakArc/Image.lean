import SPR.N9.PeakArc.Fifth

/-!
# The budget share in image coordinates

The genuine fifth point and the low pole are retained. The only
change in the secant penalty is the factor d_z / d_e below one.
-/

noncomputable section
namespace SPR.N9.PeakArc
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (den image)

variable {M : Face} (q : Secant.Peak M)

local notation "D" => den q
local notation "J" => image q

def penalty := amount M * D (z M) / D (e M)

theorem discount : penalty q ≤ amount M := by
  have he := (eP M).trans (Pz M)
  rw [penalty,div_le_iff₀ (PeakChart.pos q (he.trans (PeakChart.zt q)))]
  exact mul_le_mul_of_nonneg_left (PeakChart.anti q he).le (amount_nonneg M)

theorem transported :
    J (s M) - J (e M) < (J (z M) - J (e M)) *
      ((J (c M) - J (r M)) / (J (z M) - J (r M)) *
      ((J (f M) - J (s M)) / (J (f M) - J (c M)))) +
      (J (z M) - J (s M)) * penalty q := by
  have tz := PeakChart.zt q
  have te := ((eP M).trans (Pz M)).trans tz
  have ts := (sz M).trans tz
  have tc := (RiseData.cs M).trans ts
  have tr := (rc M).trans tc
  have tf := ((fl M).trans (lh M)).trans (PeakChart.ht q)
  have de := PeakChart.pos q te
  have ds := PeakChart.pos q ts
  have dz := PeakChart.pos q tz
  have dc := PeakChart.pos q tc
  have dr := PeakChart.pos q tr
  have df := PeakChart.pos q tf
  have hr := sub_pos.mpr ((rc M).trans (RiseData.cz M))
  have hf := sub_pos.mpr ((cv M).trans (vf M))
  have hh := record M
  rw [PeakChart.gap q ts te,PeakChart.gap q tz te,PeakChart.gap q tc tr,
    PeakChart.gap q tz tr,PeakChart.gap q tf ts,PeakChart.gap q tf tc,
    PeakChart.gap q tz ts,penalty]
  field_simp at hh ⊢
  linarith only [hh]

end SPR.N9.PeakArc
end
