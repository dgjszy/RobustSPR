import SPR.N9.Bend.Fan

/-!
# One positive-gain prefix for all five remaining regular negative patterns
-/

namespace SPR.N9.Bend

noncomputable section


open Normal Polynomial SPR.General

def directWord (d : Pattern) : Bool :=
  d.twice 1 && d.marked 2 false && d.marked 3 true && d.twice 5 &&
    (d.marked 6 false || d.marked 7 false) && d.marked 7 true

def reverseWord (d : Pattern) : Bool :=
  d.marked 1 false && (d.marked 1 true || d.marked 2 true) && d.twice 3 &&
    d.marked 5 false && d.marked 6 true && d.twice 7

def mirror (d : Pattern) : Bool :=
  d.twice 1 && d.marked 2 false && d.marked 3 true &&
    d.marked 5 false && d.marked 6 true && d.twice 7

def four (d : Pattern) : Bool := directWord d || reverseWord d

def negative := Beam.exclusion.remaining.filter (fun d => d.chart == .negative)

set_option maxHeartbeats 24000000 in
-- The kernel traverses every earlier exclusion before it counts the negative cases.
/-- The counts and the coverage use exactly the same surviving list. -/
theorem cover : negative.length = 5 ∧ (negative.filter four).length = 4 ∧
    negative.all (fun d => d.twice 4 && (four d || mirror d)) = true := by
  decide +kernel

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- All pins in the common reading are extracted from this realization. -/
theorem orientation (R : Realization K b d) (hc : d.chart = .negative) :
    Linked (raw R) (four d) := by
  have hz : d.chart.zero = false := by rw [hc]; rfl
  have ht : d.chart.top = false := by rw [hc]; rfl
  have hd : d ∈ negative := List.mem_filter.mpr ⟨Beam.exclusion.mem R,by simp [hc]⟩
  obtain ⟨h₄,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cover.2.2 _ hd)
  obtain ⟨⟨f⟩,⟨g⟩⟩ := R.twice h₄
  have hv := raw_valid R hz ht
  by_cases hq : four d = true
  · rw [hq]
    rcases Bool.or_eq_true_iff.mp hq with ha|ha
    · simp only [directWord,Bool.and_eq_true,Bool.or_eq_true] at ha
      obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₅⟩,h₆⟩,h₇⟩ := ha
      obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h₁
      obtain ⟨u⟩ := R.marked h₂
      obtain ⟨v⟩ := R.marked h₃
      obtain ⟨⟨w⟩,⟨y⟩⟩ := R.twice h₅
      obtain ⟨z⟩ := R.marked h₇
      have hm : Nonempty (Pin (raw R) 6 false) ∨ Nonempty (Pin (raw R) 7 false) := by
        rcases h₆ with h₆|h₆
        · obtain ⟨m⟩ := R.marked h₆
          exact .inl ⟨rawPin ht m⟩
        obtain ⟨m⟩ := R.marked h₆
        exact .inr ⟨rawPin ht m⟩
      obtain ⟨L,he,hy⟩ := direct hv (rawPin ht a) (rawPin ht c) (rawPin ht u)
        (rawPin ht v) (rawPin ht f) (rawPin ht g) (rawPin ht w) (rawPin ht y) hm (rawPin ht z)
      exact ⟨L,.inl he,fun _ => hy⟩
    simp only [reverseWord,Bool.and_eq_true,Bool.or_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₅⟩,h₆⟩,h₇⟩ := ha
    obtain ⟨a⟩ := R.marked h₁
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
    obtain ⟨w⟩ := R.marked h₅
    obtain ⟨y⟩ := R.marked h₆
    obtain ⟨⟨m⟩,⟨z⟩⟩ := R.twice h₇
    have hb : Nonempty (Pin (raw R) 1 true) ∨ Nonempty (Pin (raw R) 2 true) := by
      rcases h₂ with h₂|h₂
      · obtain ⟨c⟩ := R.marked h₂
        exact .inl ⟨rawPin ht c⟩
      obtain ⟨c⟩ := R.marked h₂
      exact .inr ⟨rawPin ht c⟩
    obtain ⟨L,he,hy⟩ := reverse hv (rawPin ht a) hb (rawPin ht u) (rawPin ht v)
      (rawPin ht f) (rawPin ht g) (rawPin ht w) (rawPin ht y) (rawPin ht m) (rawPin ht z)
    exact ⟨L,.inr he,fun _ => hy⟩
  have ha := (Bool.or_eq_true_iff.mp h).resolve_left hq
  rw [Bool.eq_false_iff.mpr hq]
  simp only [mirror,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₅⟩,h₆⟩,h₇⟩ := ha
  obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h₁
  obtain ⟨u⟩ := R.marked h₂
  obtain ⟨v⟩ := R.marked h₃
  obtain ⟨w⟩ := R.marked h₅
  obtain ⟨y⟩ := R.marked h₆
  obtain ⟨⟨m⟩,⟨z⟩⟩ := R.twice h₇
  exact self hv (rawPin ht a) (rawPin ht c) (rawPin ht u) (rawPin ht v)
    (rawPin ht f) (rawPin ht g) (rawPin ht w) (rawPin ht y) (rawPin ht m) (rawPin ht z)

end
end SPR.N9.Bend

