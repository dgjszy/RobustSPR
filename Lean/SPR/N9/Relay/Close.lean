import SPR.N9.Relay.Sum
import SPR.N9.Diagonal.Close

/-!
# Opposite four-cut spectra with two contacts in cell four
-/

namespace SPR.N9.Relay

noncomputable section


open Normal Fall Ratio

namespace Rows

variable (T : Rows)

theorem no_fall : ¬ T.F.Falls :=
  T.F.reject T.first3 T.F.ceiling (T.F.product T.last1) T.distance T.early

include T in
theorem impossible : False :=
  T.F.split.elim T.no_fall T.rev.no_fall

end Rows

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 1 && d.twice 3 &&
    d.twice 4 && d.twice 5 && d.twice 7
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hf⟩,hw⟩,hp⟩ := h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨f⟩,⟨g⟩⟩ := R.twice hf
    obtain ⟨⟨w⟩,⟨y⟩⟩ := R.twice hw
    obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
    exact Rows.impossible
      ⟨⟨_,raw_valid R hz ht,rawPin ht a,rawPin ht v,rawPin ht f,rawPin ht g,rawPin ht w,
        rawPin ht q⟩,rawPin ht c,rawPin ht u,rawPin ht y,rawPin ht p⟩

def exclusion : Exclusion := Diagonal.exclusion.merge direct

set_option maxHeartbeats 9000000 in
-- The kernel computes the remaining list on all five charts.
theorem count : exclusion.remaining.length = 73 := by decide +kernel

end
end SPR.N9.Relay

