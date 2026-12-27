import SPR.N8.Samples

/-!
# Identification of physical endpoint roots

At a corner, every source phase crossing equals the appropriate one of
the 21 true events. This connects the strict comparison table with actual
squared frequencies even in the presence of an unselected collision.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (hs : K.Stable)

/-- The indicated endpoint root of a band. -/
def bandPoint (j : Fin 7) (u : Bool) : ℝ := sourceRootEvents K hs (rootIndex j u)

/-- At every actual corner the crossing depends only on its corresponding end. -/
theorem sourcePhaseBands_eq (e o : Bool) (j : Fin 7) :
    sourcePhaseBands hs (parityCorner_mem K e o) j =
      bandPoint hs j (if j.val % 2 = 0 then e else o) := by
  let A := sourceRoots hs (parityCorner_mem K e o)
  let L := sourceRoots hs (parityCorner_mem K e e)
  let H := sourceRoots hs (parityCorner_mem K o o)
  have he : A.even = L.even := by
    apply evenRoots_eq_of_evenAxis_eq hs (parityCorner_mem K e o)
    rw [evenAxis_parityCorner, evenAxis_parityCorner]
  have ho : A.odd = H.odd := by
    apply oddRoots_eq_of_oddAxis_eq hs (parityCorner_mem K e o)
    rw [oddAxis_parityCorner, oddAxis_parityCorner]
  fin_cases j
  · cases e <;> exact congrFun he 0
  · cases o <;> exact congrFun ho 0
  · cases e <;> exact congrFun he 1
  · cases o <;> exact congrFun ho 1
  · cases e <;> exact congrFun he 2
  · cases o <;> exact congrFun ho 2
  · cases e <;> exact congrFun he 3

theorem sourcePhaseBands_same (j : Fin 7) (u : Bool) :
    sourcePhaseBands hs (parityCorner_mem K u u) j = bandPoint hs j u := by
  simp [sourcePhaseBands_eq hs]

theorem bandPoint_pos (j : Fin 7) (u : Bool) : 0 < bandPoint hs j u := by
  rw [← sourcePhaseBands_same]
  exact sourcePhaseBands_pos hs _ _

variable (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}
  {k : PhaseChart} {p q : ℕ}

include hf

/-- The selected end root is located strictly relative to the physical contact. -/
theorem PhaseChart.Realizes.band_order (h : PhaseChart.Realizes T B k p q)
    (i : Fin k.rows) (j : Fin 7) :
    let x := (T.frequency (k.rowIndex i))^2
    let z := bandPoint hs j (chosen (k.cell p q i) j)
    (z < x ↔ j.val < k.source p q i) ∧ (x < z ↔ k.source p q i ≤ j.val) := by
  have hcell := (T.phase_cells hs hf D B (h.mem i)).2.1
  have H := sourcePhaseBands_compare hs (T.member _) (T.physical _ (h.mem i)).1 hcell j
  rw [h.source_eq hs hf D] at H
  have hc := h.corner hs hf D i
  have he {a : ℝ[X]} (ha : K.Contains a) (e o : Bool) (ha' : a = parityCorner K e o) :
      sourcePhaseBands hs ha j =
        bandPoint hs j (if j.val % 2 = 0 then e else o) := by
    subst a
    exact sourcePhaseBands_eq hs _ _ j
  rw [he _ _ _ hc] at H
  exact H

/-- The point ordering also compares a nonselected root in a band strictly
earlier than the last band crossed, with no requirement inside the last band. -/
theorem PhaseChart.Realizes.band_lt_touch (h : PhaseChart.Realizes T B k p q)
    (i : Fin k.rows) (j : Fin 7) (u : Bool)
    (hc : Sample.before k p q (.root j u) (.touch i) = true) :
    bandPoint hs j u < (T.frequency (k.rowIndex i))^2 := by
  simp only [Sample.before, decide_eq_true_eq] at hc
  rcases hc with ⟨hj, hj' | hj'⟩
  · have hlt : k.source p q i < 8 := by
      rw [← h.source_eq hs hf D]
      exact (T.phase_cells hs hf D B (h.mem i)).2.2.2.2.1
    let l : Fin 7 := ⟨j.val+1, by omega⟩
    rw [← sourcePhaseBands_same]
    exact (sourcePhaseBands_lt hs _ (T.member (k.rowIndex i))
      (show j < l from Nat.lt_succ_self _)).trans
      ((sourcePhaseBands_compare hs (T.member _) (T.physical _ (h.mem i)).1
        (T.phase_cells hs hf D B (h.mem i)).2.1 l).1.mpr (by rw [h.source_eq hs hf D]; exact hj'))
  · exact lt_of_le_of_lt ((sourceRootEvents_strictMono hs hf).monotone hj')
      ((h.band_order hs hf D i j).1.mpr hj)

/-- The symmetric upper bound by a strictly later root. -/
theorem PhaseChart.Realizes.touch_lt_band (h : PhaseChart.Realizes T B k p q)
    (i : Fin k.rows) (j : Fin 7) (u : Bool)
    (hc : Sample.before k p q (.touch i) (.root j u) = true) :
    (T.frequency (k.rowIndex i))^2 < bandPoint hs j u := by
  simp only [Sample.before, decide_eq_true_eq] at hc
  rcases hc with ⟨hj, hj' | hj'⟩
  · let l : Fin 7 := ⟨k.source p q i, by omega⟩
    rw [← sourcePhaseBands_same]
    exact lt_trans
      ((sourcePhaseBands_compare hs (T.member _) (T.physical _ (h.mem i)).1
        (T.phase_cells hs hf D B (h.mem i)).2.1 l).2.mpr (by rw [h.source_eq hs hf D]))
      (sourcePhaseBands_lt hs (T.member (k.rowIndex i)) _ (show l < j from hj'))
  · exact lt_of_lt_of_le ((h.band_order hs hf D i j).2.mpr hj)
      ((sourceRootEvents_strictMono hs hf).monotone hj')

end
end SPR.N8
