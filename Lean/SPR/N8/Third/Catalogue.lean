import SPR.N8.Third.Exclusion
import SPR.N8.Head.Catalogue

/-!
# Actual lists after the endpoint comparison

Read the third-root obstruction in each of the two orientations.
-/

namespace SPR.N8

open SPR.General

namespace Third

/-- Look for 22337 on an endpoint chart. -/
def check (k : PhaseChart) (c : ℕ × ℕ) (d : Bool) : Bool :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 d (i 1) (i 2) (i 3)
    (i 4) (i 7))

/-- Retain pairs for which no chosen five positions yield a contradiction. -/
def keep (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  !([false,true].any fun d ↦ check k c d)

/-- Strict-box words after the endpoint comparison. -/
def finite (k : PhaseChart) := (Head.finite k).filter (keep k)

/-- Possible repeated words under the additional full-path bounds. -/
def repeated := Head.repeated.filter (keep .positive)

set_option maxHeartbeats 6000000 in
-- Evaluate all candidate paths, orientation tests and five-contact comparisons.
/-- Two removals in each of the two single-end charts. -/
theorem counts :
    [ (finite .positive).length, (finite .negative).length, (finite .infinity).length,
      (finite .origin).length, repeated.length ] = [22,22,2,2,17] := by decide +kernel

end Third

theorem Witness.third_keep {K : Box 8} (W : Witness K) : Third.keep W.chart W.cuts = true := by
  simp only [Third.keep,Bool.not_eq_true',List.any_eq_false]
  intro d _
  have h : Third.check W.chart W.cuts d = false := decide_eq_false (W.no_third _ _ _ _ _ _)
  exact fun he ↦ Bool.false_ne_true (h.symm.trans he)

theorem Witness.mem_third {K : Box 8} (W : Witness K) : W.cuts ∈ Third.finite W.chart :=
  List.mem_filter.mpr ⟨W.mem_head,W.third_keep⟩

theorem Shift.Run.mem_third {K : Box 8} (u : Shift.Run K) : u.cuts ∈ Third.repeated := by
  have h := (u.s 0).witness.third_keep
  rw [u.chart 0,u.repeated 0] at h
  exact List.mem_filter.mpr ⟨u.mem_head,h⟩

end SPR.N8
