import SPR.N9.PeakGap.Pole

/-!
# Joint price bound without either high root

The same projected distance occurs in the fourth and fifth inequalities.
Equality at the moderate threshold is included.
-/

noncomputable section
namespace SPR.N9.PeakGap
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

theorem sp : 0 < σ q := by
  have tz := PeakChart.zt q
  have hz := PeakChart.strict q (sz M) tz
  have he := PeakChart.strict q ((eP M).trans (Pz M)) tz
  have hc := PeakChart.strict q (RiseData.cz M) tz
  have hr := PeakChart.strict q ((rc M).trans (RiseData.cz M)) tz
  exact div_pos (div_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hz))
    (mul_pos (sub_pos.mpr hc) (sub_pos.mpr he))) (zero_lt_one.trans (PeakChart.factor_gt q))

theorem small (hc : PeakBand.moderate q) : σ q * PeakChart.threshold q < 1 := by
  rw [σ,div_mul_eq_mul_div,div_lt_one (zero_lt_one.trans (PeakChart.factor_gt q))]
  exact (mul_lt_of_lt_one_left (lt_trans (by norm_num) (PeakChart.threshold_gt q))
    (PeakBand.under q hc)).trans (PeakBand.ratio q)

theorem pay (hc : PeakBand.moderate q) :
    (J (l M) - J (z M)) * totalCost q < σ q * (J (h M) - J (z M)) * j q := by
  have hv := (min_lt_iff.mp (PeakChart.fourth q)).resolve_left
    (not_lt.mpr (PeakBand.under q hc).le)
  have hz := sub_pos.mpr (PeakChart.strict q ((zl M).trans (lh M)) (PeakChart.ht q))
  have hj := jp q
  have hf := zero_lt_one.trans (PeakChart.factor_gt q)
  rw [PeakChart.high,charge q] at hv
  rw [σ,PeakArc.value]
  field_simp at hv ⊢
  linarith only [hv]

theorem joint (hc : PeakBand.moderate q) :
    σ q * (J (s M) - J (e M)) * (totalCost q - σ q * PeakChart.threshold q * j q) <
      (totalCost q - σ q * j q) * (σ q * PeakChart.threshold q * (J (z M) - J (e M)) -
        (totalCost q - σ q * PeakChart.threshold q * j q)) := by
  have hu := sub_pos.mpr (PeakChart.strict q (zl M) ((lh M).trans (PeakChart.ht q)))
  refine cancel (lt_trans (by norm_num) (PeakChart.threshold_gt q))
    (sp q) (small q hc) hu (jp q) (lt_total q) ?_ ?_ (pay q hc)
  · unfold PeakBand.moderate at hc
    linarith only [hc]
  · linarith only [narrow q hc]

theorem sum_lt (hc : PeakBand.moderate q) :
    totalCost q < σ q * PeakChart.threshold q * (J (z M) - J (e M) + j q) :=
  first (lt_trans (by norm_num) (PeakChart.threshold_gt q)) (sp q) (small q hc)
    (sub_pos.mpr (PeakChart.strict q ((eP M).trans (Ps M)) ((sz M).trans (PeakChart.zt q))))
    (jp q) (lt_total q) (joint q hc)

end SPR.N9.PeakGap
end
