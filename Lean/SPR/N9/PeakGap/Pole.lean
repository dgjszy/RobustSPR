import SPR.N9.PeakGap.Cancel
import SPR.N9.PeakBand.Toll

/-!
# A common pole coordinate before and after projection

The new positive distance j is measured using the third weak
root s. Both prices use this same distance.
-/

noncomputable section
namespace SPR.N9.PeakGap
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

def j := (K M - z M) / (D (z M) * D (s M))
def totalCost := j q + PeakBand.debit q
def σ := PeakArc.value q / PeakChart.factor q

theorem jp : 0 < j q :=
  div_pos (sub_pos.mpr (E M).ik) (mul_pos (PeakChart.pos q (PeakChart.zt q))
    (PeakChart.pos q ((sz M).trans (PeakChart.zt q))))

theorem lt_total : j q < totalCost q := by
  have hp : 0 < z M - P M - R M := by linarith only [total M]
  exact lt_add_of_pos_right _ (div_pos hp
    (sq_pos_of_pos (PeakChart.pos q ((sz M).trans (PeakChart.zt q)))))

theorem charge :
    1 + PeakChart.charge q / (J (K M) - J (z M)) = totalCost q / j q := by
  have hk := PeakChart.kt q
  have hz := PeakChart.zt q
  have dz := PeakChart.pos q hz
  have dk := PeakChart.pos q hk
  have ds := PeakChart.pos q ((sz M).trans hz)
  have hi := sub_pos.mpr (E M).ik
  rw [PeakChart.charge,PeakChart.gap q hk hz,totalCost,PeakBand.debit,j]
  field_simp

theorem narrow (hc : PeakBand.moderate q) :
    (J (h M) - J (l M)) * j q < (J (l M) - J (z M)) * (J (h M) - J (s M)) := by
  have th := PeakChart.ht q
  have tl := (lh M).trans th
  have tz := PeakChart.zt q
  have ts := (sz M).trans tz
  have dz := PeakChart.pos q tz
  have dl := PeakChart.pos q tl
  have dh := PeakChart.pos q th
  have ds := PeakChart.pos q ts
  rw [j,PeakChart.gap q th tl,PeakChart.gap q tl tz,PeakChart.gap q th ts]
  field_simp
  linarith only [PeakBand.fall q hc]

end SPR.N9.PeakGap
end
