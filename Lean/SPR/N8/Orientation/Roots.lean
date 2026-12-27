import SPR.N8.Orientation.Nodes

/-!
# The three odd roots and the oriented contacts

The weak reference has a Hurwitz core and at most one origin factor.
Its phase levels 2, 4 and 6 give all three odd roots, in reverse order
when the coordinate is inverted. Both selected endpoint cases are covered.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (w : Witness K)

theorem raw_odd_level (m : ℕ) (hl : 2 ≤ m) (hu : m ≤ 6) (hm : m % 2 = 0) :
    ∃ j : Fin w.phase.rootCount, w.phase.rootLevel j = m ∧
      (oddAxis w.poly).eval (w.phase.rootEvent j) = 0 ∧
      ∀ i : Fin w.chart.rows,
        (w.phase.rootEvent j < w.raw i ↔ m ≤ w.chart.cell w.left w.right i) ∧
        (w.raw i < w.phase.rootEvent j ↔ w.chart.cell w.left w.right i < m) := by
  let r := if w.phase.origin then 1 else 0
  have hr : r ≤ 1 := by unfold r; split <;> decide
  have hh : w.phase.core.natDegree + r = w.poly.natDegree := w.phase.core_degree
  have hd : 7 ≤ w.poly.natDegree := by
    rcases (weakReference_properties w.stable w.cert).2.1 with h | h <;>
      exact le_trans (by decide) h.ge
  let j : Fin w.phase.rootCount := ⟨m-1-r, by unfold ReferencePhase.rootCount; omega⟩
  have hj : w.phase.rootLevel j = m := by
    change m - 1 - r + 1 + r = m
    omega
  refine ⟨j,hj,w.phase.odd_axis_root j (by rw [hj]; exact hm),fun i ↦ ?_⟩
  have hw := (w.rows.physical _ (w.actual.mem i)).1
  have hc := (w.rows.phase_cells w.stable w.failed w.cert w.phase (w.actual.mem i)).1
  have hx := w.phase.rootEvent_compare j hw hc
  rwa [w.actual.cells, hj] at hx

/-- The ordered odd roots bracketing a cell-one contact followed by two
cell-two contacts. Their reciprocal coordinates retain the same pattern. -/
theorem odd_roots (d : Bool) {b u v : Fin w.chart.rows}
    (hb : cell w.chart w.left w.right d b = 1) (hu : cell w.chart w.left w.right d u = 2)
    (hv : cell w.chart w.left w.right d v = 2) :
    ∃ c₁ c₂ c₃ : ℝ, w.atNode d b < c₁ ∧ c₁ < w.atNode d u ∧ w.atNode d v < c₂ ∧
      c₂ < c₃ ∧ (od d (oddAxis w.poly)).eval c₁ = 0 ∧
      (od d (oddAxis w.poly)).eval c₂ = 0 ∧ (od d (oddAxis w.poly)).eval c₃ = 0 := by
  obtain ⟨j,hj,ej,pj⟩ := w.raw_odd_level 2 le_rfl (by decide) rfl
  obtain ⟨k,hk,ek,pk⟩ := w.raw_odd_level 4 (by decide) (by decide) rfl
  obtain ⟨l,hl,el,pl⟩ := w.raw_odd_level 6 (by decide) le_rfl rfl
  have hjk : j < k := by
    unfold ReferencePhase.rootLevel at hj hk
    omega
  have hkl : k < l := by
    unfold ReferencePhase.rootLevel at hk hl
    omega
  have hroot (i : Fin w.phase.rootCount) (he : (oddAxis w.poly).eval (w.phase.rootEvent i) = 0) :
      (od d (oddAxis w.poly)).eval (coord d (w.phase.rootEvent i)) = 0 := by
    rw [od_eval d (oddAxis_degree_le (natDegree_numeratorPoly_le _))
      (w.phase.rootEvent_pos i), he]
    simp
  cases d
  · simp only [cell,idx,turn,Bool.false_eq_true,↓reduceIte] at hb hu hv
    exact ⟨_,_,_, (pj b).2.mpr (by omega), (pj u).1.mpr hu.ge,
      (pk v).2.mpr (by omega), w.phase.rootEvent_strictMono hkl, ej, ek, el⟩
  · simp only [cell,idx,turn,↓reduceIte] at hb hu hv
    refine ⟨_,_,_,?_,?_,?_,?_,hroot l el,hroot k ek,hroot j ej⟩
    · exact (inv_lt_inv₀ (w.raw_pos b.rev) (w.phase.rootEvent_pos l)).mpr
        ((pl b.rev).1.mpr (by omega))
    · exact (inv_lt_inv₀ (w.phase.rootEvent_pos l) (w.raw_pos u.rev)).mpr
        ((pl u.rev).2.mpr (by omega))
    · exact (inv_lt_inv₀ (w.raw_pos v.rev) (w.phase.rootEvent_pos k)).mpr
        ((pk v.rev).1.mpr (by omega))
    · exact (inv_lt_inv₀ (w.phase.rootEvent_pos k) (w.phase.rootEvent_pos j)).mpr
        (w.phase.rootEvent_strictMono hjk)

end
end SPR.N8.Witness
