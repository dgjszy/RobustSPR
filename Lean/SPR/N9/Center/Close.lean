import SPR.N9.Center.Left
import SPR.N9.Center.Right
import SPR.N9.Windows.Close

/-!
# Three central pairs and one outer contact

Reflected chords replace the curvature estimate on the width.
The two orientations are handled directly in the physical chart.
-/

namespace SPR.N9.Center

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 3 false) (c : Mark R 3 true)
  (u : Mark R 4 false) (v : Mark R 4 true)
  (x : Mark R 5 false) (y : Mark R 5 true) {m : Bool}

include a c u v x y in
theorem eight (w : Mark R 8 m) (ht : d.chart.top = false) : False := by
  obtain ⟨L,hL⟩ := (full_sheet R.ref false false).peel u.pos (u.pair v)
    (v.lt w (by decide)) (u.zero _ _ (by decide) (by decide))
    (v.zero _ _ (by decide) (by decide)) (w.zero _ _ (by decide) (by decide))
  have hh := Mirror.forward hL a.pos (a.pair c) (c.lt u (by decide)) (u.lt x (by decide))
    (x.pair y) (a.neighbor_pos true false true (by decide) (by decide))
    (c.neighbor_pos true false true (by decide) (by decide))
    (x.neighbor_pos false true false (by decide) (by decide))
    (y.neighbor_pos false true false (by decide) (by decide)) (from_eight a c u v w)
  exact hh.not_ge (to_eight a c u v x y w ht).le

include a c u v x y in
theorem zero (w : Mark R 0 m) (ht : d.chart.top = false) : False := by
  obtain ⟨L,hL⟩ := (full_sheet R.ref false false).peel w.pos (w.lt u (by decide))
    (u.pair v) (w.zero _ _ (by decide) (by decide))
    (u.zero _ _ (by decide) (by decide)) (v.zero _ _ (by decide) (by decide))
  have hh := Mirror.backward hL a.pos (a.pair c) (c.lt v (by decide)) (v.lt x (by decide))
    (x.pair y) (x.neighbor_pos false true false (by decide) (by decide))
    (y.neighbor_pos false true false (by decide) (by decide))
    (a.neighbor_pos true false true (by decide) (by decide))
    (c.neighbor_pos true false true (by decide) (by decide)) (from_zero u v x y w ht)
  exact hh.not_ge (to_zero w a c u v x y).le

def central : Exclusion where
  test d := !d.chart.top && d.twice 3 && d.twice 4 && d.twice 5 &&
    (d.appears 0 || d.appears 8)
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨ht,ha⟩,hu⟩,hx⟩,hw⟩ := h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    rcases hw with hw | hw
    · obtain ⟨_,⟨w⟩⟩ := R.appears hw
      exact zero a c u v x y w ht
    obtain ⟨_,⟨w⟩⟩ := R.appears hw
    exact eight a c u v x y w ht

def exclusion : Exclusion := Windows.exclusion.merge central

set_option maxHeartbeats 5000000 in
-- Both directions overlap on two of the four new exclusions.
theorem count : exclusion.remaining.length = 121 := by decide +kernel

end SPR.N9.Center
