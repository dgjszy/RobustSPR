import SPR.N8.Early.Pattern
import SPR.N8.Boundary.Exclusions

/-!
# Exact cut pairs left by the four-contact exclusion

The candidate positions are supplied to the proven physical test.
Out-of-range candidate numbers are mapped to the first position. Soundness
uses the actual order hypotheses, including when the last position is
irrelevant in an endpoint chart. The two orientations are checked separately.
-/

namespace SPR.N8

open SPR.General

namespace Early

/-- A valid physical index for every proposed position, with zero as fallback. -/
def position (k : PhaseChart) (j : ℕ) : Fin k.rows :=
  if h : j < k.rows then ⟨j,h⟩ else ⟨0, by cases k <;> decide⟩

/-- Test the selected two early, two middle, and one or two late positions. -/
def check (k : PhaseChart) (p q : ℕ) (d : Bool) (s : ℕ) : Bool :=
  let i := position k
  decide (Pattern k p q d (i s) (i (s+1)) (i (s+2)) (i (s+3)) (i (s+6)) (i (s+7)))

/-- A cut pair is retained when no contradiction is found in either reading. -/
def keep (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  !(check k c.1 c.2 false 0 || check k c.1 c.2 false 1 ||
    check k c.1 c.2 true 0 || check k c.1 c.2 true 1)

/-- Single-witness list after removing the fourteen patterns. -/
def finite (k : PhaseChart) := k.survivors.filter (keep k)

/-- Positive repeated words after both independent reductions. -/
def repeated := Shift.Run.remaining.filter (keep .positive)

set_option maxHeartbeats 6000000 in
-- Reduce all physical path tests and both orientations on each cut pair.
/-- The finite charts retain 32, 32, 4 and 4 words. Seven additional
positive pairs cannot recur on a boundary run. -/
theorem counts :
    [ (finite .positive).length, (finite .negative).length, (finite .infinity).length,
      (finite .origin).length, repeated.length ] = [32,32,4,4,25] := by decide +kernel

end Early

theorem Witness.early_keep {K : Box 8} (w : Witness K) : Early.keep w.chart w.cuts = true := by
  have h (d : Bool) (s : ℕ) : Early.check w.chart w.left w.right d s = false :=
    decide_eq_false (w.no_early _ _ _ _ _ _ _)
  simp only [Early.keep, Witness.cuts, h, Bool.false_or, Bool.not_false]

/-- No stable failure witness in any chart can have the fourteen cut
pairs ruled out by the cubic price argument. -/
theorem Witness.mem_early {K : Box 8} (w : Witness K) : w.cuts ∈ Early.finite w.chart :=
  List.mem_filter.mpr ⟨w.survives,w.early_keep⟩

theorem Shift.Run.mem_early {K : Box 8} (u : Shift.Run K) : u.cuts ∈ Early.repeated := by
  have h := (u.s 0).witness.early_keep
  rw [u.chart 0,u.repeated 0] at h
  exact List.mem_filter.mpr ⟨u.mem_remaining,h⟩

end SPR.N8
