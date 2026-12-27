import SPR.N9.Outside.Early
import SPR.N9.Outside.Late
import SPR.N9.Center.Close

/-!
# The exterior pairs 11 and 77 on either side of three upper contacts

Compares both bounds on the same cubic residual. The intermediate
fourth-cell contact and last slot control actual roots of the lower edges.
-/

namespace SPR.N9.Outside

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 1 false) (c : Mark R 1 true)
  (u : Mark R 2 false) (v : Mark R 2 true)
  (m : Mark R 4 false) (w : Mark R 6 true)
  (x : Mark R 7 false) (y : Mark R 7 true) (l : Mark R 8 false)

include a c u v m w x y l in
theorem impossible (ht : d.chart.top = false) : False := by
  obtain ⟨L,hL⟩ := (full_sheet R.ref true true).peel u.pos (u.pair v)
    (v.lt w (by decide)) (u.zero _ _ (by decide) (by decide))
    (v.zero _ _ (by decide) (by decide)) (w.zero _ _ (by decide) (by decide))
  have hh := Mirror.forward hL a.pos (a.pair c) (c.lt u (by decide)) (u.lt x (by decide))
    (x.pair y) (a.neighbor_pos true true false (by decide) (by decide))
    (c.neighbor_pos true true false (by decide) (by decide))
    (x.neighbor_pos false false true (by decide) (by decide))
    (y.neighbor_pos false false true (by decide) (by decide)) (early a c u v w)
  exact hh.not_ge (late a c u v m w x y l ht).le

def exterior : Exclusion where
  test d := !d.chart.top && d.twice 1 && d.twice 2 && d.marked 4 false &&
    d.marked 6 true && d.twice 7 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨ht,ha⟩,hu⟩,hm⟩,hw⟩,hx⟩,hl⟩ := h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨m⟩ := R.marked hm
    obtain ⟨w⟩ := R.marked hw
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨l⟩ := R.marked hl
    exact impossible a c u v m w x y l ht

def exclusion : Exclusion := Center.exclusion.merge exterior

set_option maxHeartbeats 5000000 in
-- Re-evaluate the merged tests on all five charts with kernel reduction.
theorem count : exclusion.remaining.length = 120 := by decide +kernel

end SPR.N9.Outside

