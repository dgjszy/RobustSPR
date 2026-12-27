import SPR.N8.Middle.Exclusion
import SPR.N8.ThreePairs.Catalogue

/-!
# Actual lists after the middle-pair comparison

The first contact of the pattern can be the first or third physical
row. The last contact may be separated from the pairs by unused rows.
The filters test both the given and the reciprocal reading.
-/

namespace SPR.N8

open SPR.General

namespace Middle

/-- Look for three pairs starting at s and a cell-seven row at w. -/
def check (k : PhaseChart) (c : ℕ × ℕ) (d : Bool) (s w : ℕ) : Bool :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 d (i s) (i (s+1)) (i (s+2)) (i (s+3))
    (i (s+4)) (i (s+5)) (i w))

/-- Retain pairs for which no chosen seven positions yield a contradiction. -/
def keep (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  !([false,true].any fun d ↦ [0,2].any fun s ↦ [8].any fun w ↦ check k c d s w)

/-- Strict-box words after the middle-pair comparison. -/
def finite (k : PhaseChart) := (Chord.finite k).filter (keep k)

/-- Possible repeated words under the additional full-path bounds. -/
def repeated := Chord.repeated.filter (keep .positive)

set_option maxHeartbeats 6000000 in
-- Evaluate all candidate paths, orientation tests and seven-contact comparisons.
/-- Six more single-witness exclusions, three also in the repeated list. -/
theorem counts :
    [ (finite .positive).length, (finite .negative).length, (finite .infinity).length,
      (finite .origin).length, repeated.length ] = [25,25,4,4,20] := by decide +kernel

end Middle

theorem Witness.middle_keep {K : Box 8} (W : Witness K) : Middle.keep W.chart W.cuts = true := by
  simp only [Middle.keep,Bool.not_eq_true',List.any_eq_false]
  intro d _ hd
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp hd
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp hs
  have hn : Middle.check W.chart W.cuts d s w = false :=
    decide_eq_false (W.no_middle _ _ _ _ _ _ _ _)
  exact Bool.false_ne_true (hn.symm.trans hw)

theorem Witness.mem_middle {K : Box 8} (W : Witness K) : W.cuts ∈ Middle.finite W.chart :=
  List.mem_filter.mpr ⟨W.mem_chord,W.middle_keep⟩

theorem Shift.Run.mem_middle {K : Box 8} (u : Shift.Run K) : u.cuts ∈ Middle.repeated := by
  have h := (u.s 0).witness.middle_keep
  rw [u.chart 0,u.repeated 0] at h
  exact List.mem_filter.mpr ⟨u.mem_chord,h⟩

end SPR.N8
