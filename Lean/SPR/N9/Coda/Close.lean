import SPR.N9.Coda.Source
import SPR.N9.Coda.Harmonic
import SPR.N9.FullCell.Sound
import SPR.N9.FullCell.Cover
import SPR.N9.LongPair.Close

/-!
# The direct 0112344667 pattern via a common quadratic
-/
namespace SPR.N9.Coda
noncomputable section

open Normal SPR.General.Loss

/-- The radius read at the late peak applies to the same normalized quadratic
used in all four interior tests. -/
theorem impossible (L : Frame) : False := by
  obtain ⟨A⟩ := L.lower
  exact FullCell.refute FullCell.Cell.cover (L.tests A (L.radius A))

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true && d.twice 1 &&
    d.marked 2 false && d.twice 4 && d.twice 6 && d.marked 7 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,h₀⟩,h₁⟩,h₂⟩,h₄⟩,h₆⟩,h₇⟩ := h
    obtain ⟨t⟩ := R.marked h₀
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h₁
    obtain ⟨w⟩ := R.marked h₂
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h₄
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₆
    obtain ⟨p⟩ := R.marked h₇
    refine impossible ⟨_,raw_valid R hz ht,rawPin ht t,rawPin ht a,rawPin ht c,rawPin ht w,
      rawPin ht x,rawPin ht y,rawPin ht u,rawPin ht v,rawPin ht p,?_⟩
    change (width K true).natDegree ≤ 3
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [width_coeff,dif_neg]
    simp only [Bool.toNat_true]
    omega

def exclusion : Exclusion := LongPair.exclusion.merge direct

set_option maxHeartbeats 30000000 in
-- Count all five charts with endpoint flags and signs fixed by the realization.
theorem count : exclusion.remaining.length = 19 := by decide +kernel

end
end SPR.N9.Coda
