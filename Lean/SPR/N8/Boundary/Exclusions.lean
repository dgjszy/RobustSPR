import SPR.N8.Boundary.Comparisons

/-!
# Eight exclusions and four non-drop conclusions on actual runs

A first upper-even or first lower-odd root cannot approach the translated
origin. This excludes two entire groups of repeated words. For three
other words the first contact itself approaches zero. For the remaining
long word the extra last root gives non-drop of the even weak axis.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General FullPaths
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

private theorem actual (i : ℕ) :
    PhaseChart.Realizes (u.s i).witness.rows (u.s i).witness.phase .positive
      u.cuts.1 u.cuts.2 := by
  rw [← u.repeated i]
  exact (u.s i).witness.positive_chart (u.chart i)

/-- The six upper T paths contradict the strictly positive upper constant. -/
theorem not_upper : u.cuts ∉ upper := by
  intro hc
  let z (i : ℕ) := bandPoint (u.s i).witness.stable 0 true
  have h (i : ℕ) : FullBounds (u.test (.even true) i) 11 (u.s i).lastRoot (z i) :=
    (u.actual i).upper_bounds (u.s i).witness.stable (u.s i).witness.failed
      (u.s i).witness.cert hc
  have hz := (u.T_bound h (fun i ↦ (bandPoint_pos (u.s i).witness.stable 0 true).le)).2
  have he (i : ℕ) : (evenEnd (u.s i).source true).eval (z i) = 0 :=
    bandEnd_root (u.s i).witness.stable 0 true
  have hf := u.tend_upper hz
  simp only [he] at hf
  exact u.upper_zero.ne (tendsto_nhds_unique tendsto_const_nhds hf)

/-- The two lower T paths contradict the strictly positive lower odd constant. -/
theorem not_lower : u.cuts ∉ lower := by
  intro hc
  let z (i : ℕ) := bandPoint (u.s i).witness.stable 1 false
  have h (i : ℕ) : FullBounds (u.test (.even false) i) 11 (u.s i).lastRoot (z i) :=
    (u.actual i).lower_bounds (u.s i).witness.stable (u.s i).witness.failed
      (u.s i).witness.cert hc
  have hz := (u.T_bound h (fun i ↦ (bandPoint_pos (u.s i).witness.stable 1 false).le)).2
  have he (i : ℕ) : (oddEnd (u.s i).source false).eval (z i) = 0 :=
    bandEnd_root (u.s i).witness.stable 1 false
  have hf := u.tend_end hz false
  simp only [he] at hf
  exact (u.odd_zero false).ne (tendsto_nhds_unique tendsto_const_nhds hf)

/-- For the three initial paths the first squared frequency tends to zero. -/
theorem initial_limit (hc : u.cuts ∈ initial) :
    0 < u.top ∧ Tendsto (fun i ↦ (u.s i).node) atTop (𝓝 0) := by
  apply u.T_bound (v := false)
  · intro i
    exact (u.actual i).initial_bounds (u.s i).witness.stable (u.s i).witness.failed
      (u.s i).witness.cert hc
  · intro i
    exact ((u.actual i).physical_pos 0).1.le

/-- For 012334566 the limiting eighth coefficient is strictly positive. -/
theorem long_limit (hc : u.cuts ∈ long) : 0 < u.top := by
  apply u.L_bound (z := fun i ↦ (u.s i).node)
  intro i
  exact (u.actual i).long_bounds (u.s i).witness.stable (u.s i).witness.failed
    (u.s i).witness.cert hc

/-- The exact list for a positive run, distinct from the unrestricted
positive chart of a single finite certificate. -/
def remaining := PhaseChart.positive.survivors.filter
  (fun d ↦ decide (d ∉ upper ∧ d ∉ lower))

theorem mem_remaining : u.cuts ∈ remaining :=
  List.mem_filter.mpr ⟨u.survives, decide_eq_true ⟨u.not_upper,u.not_lower⟩⟩

set_option maxHeartbeats 2000000 in
-- Evaluate the finite path filters and the final two groups in the kernel.
theorem remaining_count : remaining.length = 29 := by decide +kernel

end
end SPR.N8.Shift.Run
