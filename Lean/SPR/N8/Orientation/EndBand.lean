import SPR.N8.Orientation.OneEnd

/-!
# The third upper odd root on an endpoint chart

The common weak phase limits the distance to each actual source phase
by one quadrant. At the two adjacent even weak roots this gives a
closed bracket. Strictness later follows from the factored spectrum.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K)

theorem weak_bracket (i : Fin 7) (e : Bool) (j : Fin W.phase.rootCount) :
    (W.phase.rootLevel j = i.val + 2 → bandPoint W.stable i e ≤ W.phase.rootEvent j) ∧
    (W.phase.rootLevel j = i.val → W.phase.rootEvent j ≤ bandPoint W.stable i e) := by
  let a := parityCorner K e e
  have ha : K.Contains a := parityCorner_mem K e e
  have hs := W.stable _ ha
  have hm := rootPhase_strictMono hs (by rw [ha.2.1]; decide)
  have hw := (weakReference_properties W.stable W.cert).2.2.2.1
  have hh := W.phase.gap_mem ha.1 hs (hw _ ha) (Real.sqrt_nonneg (W.phase.rootEvent j))
  rw [W.phase.rootEvent_angle] at hh
  have he := sourcePhaseBands_phase W.stable ha i
  rw [← sourcePhaseBands_same]
  constructor
  · intro hij
    apply le_of_not_gt
    intro h
    have hlt := hm (Real.sqrt_lt_sqrt (W.phase.rootEvent_pos j).le h)
    rw [hij] at hh
    push_cast at hh
    linarith! only [hh.1,he,hlt]
  · intro hji
    apply le_of_not_gt
    intro h
    have hlt := hm (Real.sqrt_lt_sqrt (sourcePhaseBands_pos W.stable ha i).le h)
    rw [hji] at hh
    linarith! only [hh.2,he,hlt]

theorem OneEnd.bracket {W : Witness K} {d : Bool} (R : W.OneEnd d) :
    R.root 3 ≤ W.band d 5 true ∧ W.band d 5 true ≤ R.root 5 := by
  have h₁ := R.level 3
  have h₂ := R.level 5
  cases d
  · exact ⟨(W.weak_bracket 5 true _).2 h₁,(W.weak_bracket 5 true _).1 h₂⟩
  · have hp := bandPoint_pos W.stable 1 false
    exact ⟨(inv_le_inv₀ (R.pos (idx true 3)) hp).mpr ((W.weak_bracket 1 false _).1 h₁),
      (inv_le_inv₀ hp (R.pos (idx true 5))).mpr ((W.weak_bracket 1 false _).2 h₂)⟩

end
end SPR.N8.Witness
