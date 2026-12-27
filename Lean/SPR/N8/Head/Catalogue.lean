import SPR.N8.Head.Exclusion
import SPR.N8.Middle.Catalogue

/-!
# Actual lists after the head comparison

Read the initial seven physical rows in each of the two orientations.
-/

namespace SPR.N8

open SPR.General

namespace Head

/-- Look for a head and three pairs. -/
def check (k : PhaseChart) (c : ℕ × ℕ) (d : Bool) : Bool :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 d (i 0) (i 1) (i 2) (i 3)
    (i 4) (i 5) (i 6))

/-- Retain pairs for which no chosen seven positions yield a contradiction. -/
def keep (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  !([false,true].any fun d ↦ check k c d)

/-- Strict-box words after the head comparison. -/
def finite (k : PhaseChart) := (Middle.finite k).filter (keep k)

/-- Possible repeated words under the additional full-path bounds. -/
def repeated := Middle.repeated.filter (keep .positive)

set_option maxHeartbeats 6000000 in
-- Evaluate all candidate paths, orientation tests and seven-contact comparisons.
/-- Six more single-witness exclusions, three also in the repeated list. -/
theorem counts :
    [ (finite .positive).length, (finite .negative).length, (finite .infinity).length,
      (finite .origin).length, repeated.length ] = [22,22,4,4,17] := by decide +kernel

end Head

theorem Witness.head_keep {K : Box 8} (W : Witness K) : Head.keep W.chart W.cuts = true := by
  simp only [Head.keep,Bool.not_eq_true',List.any_eq_false]
  intro d _
  have h : Head.check W.chart W.cuts d = false := decide_eq_false (W.no_head _ _ _ _ _ _ _ _)
  exact fun he ↦ Bool.false_ne_true (h.symm.trans he)

theorem Witness.mem_head {K : Box 8} (W : Witness K) : W.cuts ∈ Head.finite W.chart :=
  List.mem_filter.mpr ⟨W.mem_middle,W.head_keep⟩

theorem Shift.Run.mem_head {K : Box 8} (u : Shift.Run K) : u.cuts ∈ Head.repeated := by
  have h := (u.s 0).witness.head_keep
  rw [u.chart 0,u.repeated 0] at h
  exact List.mem_filter.mpr ⟨u.mem_middle,h⟩

end SPR.N8
