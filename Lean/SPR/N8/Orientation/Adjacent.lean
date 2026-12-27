import SPR.N8.Orientation.FullRoots

/-!
# Weak roots between adjacent source bands

The closed phase gap compares the reference crossing with either end
of either neighbouring band. Reversing swaps the two comparisons and
uses the parity-dependent change of endpoint.
-/

namespace SPR.N8.Witness.Regular

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} {W : Witness K} (R : W.Regular)

private theorem bracket (i j : Fin 7) (e : Bool) :
    (i.val + 1 = j.val → bandPoint W.stable i e ≤ R.rawRoot j) ∧
    (j.val + 1 = i.val → R.rawRoot j ≤ bandPoint W.stable i e) := by
  let a := parityCorner K e e
  have ha : K.Contains a := parityCorner_mem K e e
  have hs := W.stable _ ha
  have hm := rootPhase_strictMono hs (by rw [ha.2.1]; decide)
  have hw := (weakReference_properties W.stable W.cert).2.2.2.1
  have hh := W.phase.gap_mem ha.1 hs (hw _ ha) (Real.sqrt_nonneg (R.rawRoot j))
  rw [rawRoot,W.phase.rootEvent_angle,R.level] at hh
  have he := sourcePhaseBands_phase W.stable ha i
  rw [← sourcePhaseBands_same]
  constructor
  · intro hij
    apply le_of_not_gt
    intro h
    have hlt := hm (Real.sqrt_lt_sqrt (R.pos j).le h)
    rw [← hij] at hh
    push_cast at hh
    linarith! only [hh.1,he,hlt]
  · intro hji
    apply le_of_not_gt
    intro h
    have hlt := hm (Real.sqrt_lt_sqrt (sourcePhaseBands_pos W.stable ha i).le h)
    rw [hji] at hh
    linarith! only [hh.2,he,hlt]

theorem band_le (d : Bool) {i j : Fin 7} (e : Bool) (h : i.val + 1 = j.val) :
    W.band d i e ≤ R.root d j := by
  cases d
  · exact (R.bracket i j (side false i e)).1 h
  · exact (inv_le_inv₀ (bandPoint_pos W.stable i.rev (side true i e)) (R.pos j.rev)).mpr
      ((R.bracket i.rev j.rev _).2 (by simp only [Fin.val_rev]; omega))

theorem le_band (d : Bool) {i j : Fin 7} (e : Bool) (h : j.val + 1 = i.val) :
    R.root d j ≤ W.band d i e := by
  cases d
  · exact (R.bracket i j (side false i e)).2 h
  · exact (inv_le_inv₀ (R.pos j.rev) (bandPoint_pos W.stable i.rev (side true i e))).mpr
      ((R.bracket i.rev j.rev _).1 (by simp only [Fin.val_rev]; omega))

end
end SPR.N8.Witness.Regular
