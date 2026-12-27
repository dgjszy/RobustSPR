import SPR.N9.Diagonal.Compare
import SPR.N9.Span.Close

/-!
# Two opposite saturated spectra and an additional high contact
-/

namespace SPR.N9.Diagonal

noncomputable section


open Normal Ratio SPR.General.Loss

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 1 && d.twice 3 &&
    d.twice 5 && d.twice 7 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hw⟩,hp⟩,he⟩ := h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨w⟩,⟨y⟩⟩ := R.twice hw
    obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
    obtain ⟨t⟩ := R.marked he
    apply Layout.impossible ⟨_,raw_valid R hz ht,?_,rawPin ht a,rawPin ht c,
      rawPin ht u,rawPin ht v,rawPin ht w,rawPin ht y,rawPin ht p,rawPin ht q⟩ (rawPin ht t)
    apply sub_eq_zero.mp
    rw [← Polynomial.coeff_sub]
    change (width K true).coeff 4 = 0
    rw [width_coeff,dif_neg (by decide)]

def exclusion : Exclusion := Span.exclusion.merge direct

set_option maxHeartbeats 9000000 in
-- Computation traverses all five charts using the same predicate as the proof.
theorem count : exclusion.remaining.length = 74 := by decide +kernel

end
end SPR.N9.Diagonal

