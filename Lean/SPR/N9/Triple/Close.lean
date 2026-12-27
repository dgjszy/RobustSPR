import SPR.N9.Triple.Three
import SPR.N9.Triple.Five
import SPR.N9.Triple.Outside
import SPR.N9.Outer.Close

/-!
# Three double cells and a free mark

The four chord bounds on the original upper spectrum exclude both
orientations. No condition on the direction of the free mark is imposed.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {p : Bool}

def Pattern.appears (d : Pattern) (r : ℕ) : Bool :=
  d.marked r false || d.marked r true

theorem Realization.appears (R : Realization K b d) {r : ℕ} (h : d.appears r) :
    ∃ p, Nonempty (Mark R r p) := by
  rcases Bool.or_eq_true_iff.mp h with hh | hh
  · exact ⟨false,R.marked hh⟩
  · exact ⟨true,R.marked hh⟩

namespace Triple

theorem forward (a : Mark R 1 false) (c : Mark R 1 true)
    (u : Mark R 2 false) (v : Mark R 2 true)
    (x : Mark R 3 false) (y : Mark R 3 true) (w : Mark R 6 p) : False := by
  have h := three_chord (full_sheet R.ref true true) (k := 1) (.inl rfl)
    u.pos (u.pair v) (v.lt w (by decide))
    (u.zero _ _ (by decide) (by decide)) (v.zero _ _ (by decide) (by decide))
    (w.zero _ _ (by decide) (by decide))
    a.pos (a.pair c) x.pos (x.pair y) (a.lt x (by decide)).le (c.lt y (by decide)).le
    (a.neighbor_pos true true false (by decide) (by decide))
    (c.neighbor_pos true true false (by decide) (by decide))
    (x.neighbor_pos false false true (by decide) (by decide))
    (y.neighbor_pos false false true (by decide) (by decide))
    (by simpa only [Nat.cast_one,one_mul] using first a c u v w)
  simp only [Nat.cast_one,one_mul] at h
  exact h.not_ge (three u v x y w).le

theorem backward (a : Mark R 2 p) (x : Mark R 5 false) (y : Mark R 5 true)
    (w : Mark R 6 false) (z : Mark R 6 true)
    (m : Mark R 7 false) (n : Mark R 7 true) (ht : d.chart.top = false) : False := by
  have h := three_chord (full_sheet R.ref true true) (k := 2) (.inr rfl)
    a.pos (a.lt w (by decide)) (w.pair z)
    (a.zero _ _ (by decide) (by decide)) (w.zero _ _ (by decide) (by decide))
    (z.zero _ _ (by decide) (by decide))
    x.pos (x.pair y) m.pos (m.pair n) (x.lt m (by decide)).le (y.lt n (by decide)).le
    (x.neighbor_pos true true false (by decide) (by decide))
    (y.neighbor_pos true true false (by decide) (by decide))
    (m.neighbor_pos false false true (by decide) (by decide))
    (n.neighbor_pos false false true (by decide) (by decide))
    (by simpa only [Nat.cast_ofNat] using five a x y w z)
  simp only [Nat.cast_ofNat] at h
  exact h.not_ge (last a w z m n ht).le

def left : Exclusion where
  test d := d.twice 1 && d.twice 2 && d.twice 3 && d.appears 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h.1.1.1
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h.1.1.2
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.1.2
    obtain ⟨_,⟨w⟩⟩ := R.appears h.2
    exact forward a c u v x y w

def right : Exclusion where
  test d := d.appears 2 && d.twice 5 && d.twice 6 && d.twice 7
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨_,⟨a⟩⟩ := R.appears h.1.1.1
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.1.1.2
    obtain ⟨⟨w⟩,⟨z⟩⟩ := R.twice h.1.2
    obtain ⟨⟨m⟩,⟨n⟩⟩ := R.twice h.2
    have ht : d.hit true 3 true := (Bool.and_eq_true_iff.mp h.2).2
    exact backward a x y w z m n (R.high_hit ht)

def exclusion : Exclusion := Outer.exclusion.merge (left.merge right)

set_option maxHeartbeats 4000000 in
-- Count distinct survivors after the original and reflected configurations.
theorem count : exclusion.remaining.length = 141 := by decide +kernel

end Triple
end SPR.N9

