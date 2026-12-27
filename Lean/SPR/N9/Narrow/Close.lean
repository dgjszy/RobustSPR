import SPR.N9.Narrow.Exclude
import SPR.N9.Minor.Close

/-!
# Elimination of the regular self-reciprocal negative sector 1233445567
-/

namespace SPR.N9.Narrow

noncomputable section


open Normal

/-- The occurrence of 1−, 2+, 33, 44 forces a nonpositive gain in this reading. -/
theorem one_side {D : Data} (h : D.Valid) (a : Pin D 1 false) (b : Pin D 2 true)
    (u : Pin D 3 false) (v : Pin D 3 true) (f : Pin D 4 false) (g : Pin D 4 true) :
    SplitGain.gain D f.t g.t ≤ 0 := by
  by_contra! hg
  obtain ⟨L,⟨w⟩⟩ := SplitGain.choose h a u v f g b hg
  obtain ⟨H⟩ := L.resolution
  exact Billing.Site.impossible ⟨L,H,w⟩

/-- Two actual readings of the same central pair. -/
theorem impossible {D : Data} (h : D.Valid) (a : Pin D 1 false) (b : Pin D 2 true)
    (u : Pin D 3 false) (v : Pin D 3 true) (f : Pin D 4 false) (g : Pin D 4 true)
    (p : Pin D 5 false) (q : Pin D 5 true) (w : Pin D 6 false) (z : Pin D 7 true) :
    False := by
  apply (SplitGain.allocate h f g).not_ge
  exact add_nonpos (one_side h a b u v f g) (one_side h.flip
    (Pin.reverse h (by decide) (by decide) z)
    (Pin.reverse h (by decide) (by decide) w)
    (Pin.reverse h (by decide) (by decide) q)
    (Pin.reverse h (by decide) (by decide) p)
    (Pin.reverse h (by decide) (by decide) g)
    (Pin.reverse h (by decide) (by decide) f))

def sector : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 1 false && d.marked 2 true &&
    d.twice 3 && d.twice 4 && d.twice 5 && d.marked 6 false && d.marked 7 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
    obtain ⟨a⟩ := R.marked h₁
    obtain ⟨c⟩ := R.marked h₂
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
    obtain ⟨⟨f⟩,⟨g⟩⟩ := R.twice h₄
    obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice h₅
    obtain ⟨w⟩ := R.marked h₆
    obtain ⟨z⟩ := R.marked h₇
    exact impossible (raw_valid R hz ht) (rawPin ht a) (rawPin ht c)
      (rawPin ht u) (rawPin ht v) (rawPin ht f) (rawPin ht g)
      (rawPin ht p) (rawPin ht q) (rawPin ht w) (rawPin ht z)

def exclusion : Exclusion := Minor.exclusion.merge sector

set_option maxHeartbeats 12000000 in
-- The list includes all prior tests on the 200 initial patterns.
theorem count : exclusion.remaining.length = 32 := by decide +kernel

end
end SPR.N9.Narrow

