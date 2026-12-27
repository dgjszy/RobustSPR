import SPR.N9.Arc.Conflict
import SPR.N9.Horizon.Close

/-!
# The lower diagonal four-cut with pairs in cells one and three

This use of the cubic odd width is restricted to the direct chart.
-/

namespace SPR.N9.Arc

open Normal Ratio SPR.General.Loss

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true &&
    d.twice 1 && d.twice 3 && d.twice 4 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩,hw⟩ := h
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨w⟩ := R.marked hw
    apply Layout.impossible ⟨_,raw_valid R hz ht,rawPin ht τ,rawPin ht a,rawPin ht c,
      rawPin ht x,rawPin ht y,rawPin ht w⟩ (rawPin ht u) (rawPin ht v)
    change (width K true).natDegree ≤ 3
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [width_coeff,dif_neg]
    simp only [Bool.toNat_true]
    omega

def exclusion : Exclusion := Horizon.exclusion.merge direct

set_option maxHeartbeats 9000000 in
-- Computation traverses the complete list of regular and endpoint patterns.
theorem count : exclusion.remaining.length = 79 := by decide +kernel

end SPR.N9.Arc

