import SPR.N9.Mirror.Charts
import SPR.N9.Mirror.Four
import SPR.N9.Mirror.Opposite
import SPR.N9.Triple.Close

/-!
# The middle three-pair exclusion by reflected chords

This proof uses no differentiation of widths or contact equations.
Both implications act on the given realization with the original axes.
-/

namespace SPR.N9.Mirror

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {m : Bool}

theorem no_left (u : Mark R 2 false) (v : Mark R 2 true) (x : Mark R 3 false)
    (y : Mark R 3 true) (p : Mark R 4 false) (q : Mark R 4 true) (w : Mark R 7 m) :
    False := by
  obtain ⟨L,hL⟩ := (full_sheet R.ref false true).peel x.pos (x.pair y)
    (y.lt w (by decide)) (x.zero _ _ (by decide) (by decide))
    (y.zero _ _ (by decide) (by decide)) (w.zero _ _ (by decide) (by decide))
  have hh := forward hL u.pos (u.pair v) (v.lt x (by decide)) (x.lt p (by decide))
    (p.pair q) (u.neighbor_pos false true true (by decide) (by decide))
    (v.neighbor_pos false true true (by decide) (by decide))
    (p.neighbor_pos true false false (by decide) (by decide))
    (q.neighbor_pos true false false (by decide) (by decide)) (early u v x y w)
  exact hh.not_ge (four_upper u v x y p q w).le

theorem no_right (w : Mark R 1 m) (p : Mark R 4 false) (q : Mark R 4 true)
    (x : Mark R 5 false) (y : Mark R 5 true) (u : Mark R 6 false) (v : Mark R 6 true) :
    False := by
  obtain ⟨L,hL⟩ := (full_sheet R.ref true false).peel w.pos (w.lt x (by decide))
    (x.pair y) (w.zero _ _ (by decide) (by decide))
    (x.zero _ _ (by decide) (by decide)) (y.zero _ _ (by decide) (by decide))
  have hh := backward hL p.pos (p.pair q) (q.lt y (by decide)) (y.lt u (by decide))
    (u.pair v) (u.neighbor_pos true true true (by decide) (by decide))
    (v.neighbor_pos true true true (by decide) (by decide))
    (p.neighbor_pos false false false (by decide) (by decide))
    (q.neighbor_pos false false false (by decide) (by decide)) (late w x y u v)
  exact hh.not_ge (four_lower w p q x y u v).le

def left : Exclusion where
  test d := d.twice 2 && d.twice 3 && d.twice 4 && d.appears 7
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h.1.1.1
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.1.1.2
    obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice h.1.2
    obtain ⟨_,⟨w⟩⟩ := R.appears h.2
    exact no_left u v x y p q w

def right : Exclusion where
  test d := d.appears 1 && d.twice 4 && d.twice 5 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨_,⟨w⟩⟩ := R.appears h.1.1.1
    obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice h.1.1.2
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.1.2
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h.2
    exact no_right w p q x y u v

def exclusion : Exclusion := Triple.exclusion.merge (left.merge right)

set_option maxHeartbeats 4000000 in
-- Compute the size after all four classes, on the original cut table.
theorem count : exclusion.remaining.length = 129 := by decide +kernel

end SPR.N9.Mirror

