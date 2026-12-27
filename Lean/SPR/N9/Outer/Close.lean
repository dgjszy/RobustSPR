import SPR.N9.Outer.Both
import SPR.N9.Outer.Two
import SPR.N9.Outer.Seven
import SPR.N9.Exchange.Close

/-!
# Four outer-pair exclusions

All tests use the four physical spectra on the original ten nodes.
The double-endpoint test has only three positive double zeros.
-/

namespace SPR.N9.Outer

def six : Exclusion where
  test d := d.twice 1 && d.twice 5 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h.1.1
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h.1.2
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.2
    exact no_six a c u v x y

def two : Exclusion where
  test d := d.twice 2 && d.twice 3 && d.twice 7
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.1.1
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h.1.2
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h.2
    have ht : d.hit true 3 true := (Bool.and_eq_true_iff.mp h.2).2
    exact no_two x y u v a c (R.high_hit ht)

def both : Exclusion where
  test d := d.chart.zero && d.chart.top && d.marked 1 true && d.twice 5 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨c⟩ := R.marked h.1.1.2
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h.1.2
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.2
    exact no_both h.1.1.1.1 h.1.1.1.2 c u v x y

def seven : Exclusion where
  test d := d.marked 0 true && d.twice 4 && d.twice 7 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a⟩ := R.marked h.1.1.1
    obtain ⟨⟨m⟩,⟨n⟩⟩ := R.twice h.1.1.2
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.1.2
    obtain ⟨l⟩ := R.marked h.2
    exact no_seven a m n x y l

/-- All certified two-point tests, including the direct exchange proof. -/
def exclusion : Exclusion :=
  Exchange.exclusion.merge ((six.merge two).merge (both.merge seven))

set_option maxHeartbeats 4000000 in
-- Evaluate the union on the kernel-defined initial list, with overlaps removed.
theorem count : exclusion.remaining.length = 151 := by decide +kernel

end SPR.N9.Outer

