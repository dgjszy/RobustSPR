import SPR.N8.Orientation.Bands
import SPR.N8.Orientation.Roots

/-!
# Position of the middle weak odd root

The phase difference is at most one quadrant at each physical frequency.
At the middle weak odd root the source phase is therefore between levels
three and five. These closed inequalities suffice for the chord comparison.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K)

private theorem middle_bracket {i : Fin W.phase.rootCount} (hi : W.phase.rootLevel i = 4) :
    bandPoint W.stable 2 false ≤ W.phase.rootEvent i ∧
      W.phase.rootEvent i ≤ bandPoint W.stable 4 false := by
  let a := parityCorner K false false
  have ha : K.Contains a := parityCorner_mem K false false
  have hs := W.stable _ ha
  have hm := rootPhase_strictMono hs (by rw [ha.2.1]; decide)
  have hw := (weakReference_properties W.stable W.cert).2.2.2.1
  have hp := W.phase.rootEvent_pos i
  have hh := W.phase.gap_mem ha.1 hs (hw _ ha) (Real.sqrt_nonneg (W.phase.rootEvent i))
  rw [W.phase.rootEvent_angle,hi] at hh
  have h₂ := sourcePhaseBands_phase W.stable ha 2
  have h₄ := sourcePhaseBands_phase W.stable ha 4
  rw [show (2 : Fin 7).val = 2 by rfl] at h₂
  rw [show (4 : Fin 7).val = 4 by rfl] at h₄
  norm_num only [Nat.cast_ofNat] at h₂ h₄ hh
  rw [← sourcePhaseBands_same, ← sourcePhaseBands_same]
  constructor
  · apply le_of_not_gt
    intro h
    have hlt := hm (Real.sqrt_lt_sqrt hp.le h)
    linarith only [h₂,hh.1,hlt]
  · apply le_of_not_gt
    intro h
    have hlt := hm (Real.sqrt_lt_sqrt (sourcePhaseBands_pos W.stable ha 4).le h)
    linarith only [h₄,hh.2,hlt]

theorem middle_le (d : Bool) {i : Fin W.phase.rootCount} (hi : W.phase.rootLevel i = 4) :
    coord d (W.phase.rootEvent i) ≤ W.band d 4 false := by
  cases d
  · exact (W.middle_bracket hi).2
  · exact (inv_le_inv₀ (W.phase.rootEvent_pos i) (bandPoint_pos W.stable 2 false)).mpr
      (W.middle_bracket hi).1

/-- Oriented weak roots relative to the contacts used in the three-pair
case. The middle root is also compared with the third lower even root. -/
theorem odd_layout (d : Bool) {b u y w : Fin W.chart.rows}
    (hb : cell W.chart W.left W.right d b = 1) (hu : cell W.chart W.left W.right d u = 2)
    (hy : cell W.chart W.left W.right d y = 3) (hw : cell W.chart W.left W.right d w = 6) :
    ∃ c₁ c₂ c₃ : ℝ, W.atNode d b < c₁ ∧ c₁ < W.atNode d u ∧ W.atNode d y < c₂ ∧
      c₂ ≤ W.band d 4 false ∧ c₂ < c₃ ∧ c₃ < W.atNode d w ∧
      (od d (oddAxis W.poly)).eval c₁ = 0 ∧ (od d (oddAxis W.poly)).eval c₂ = 0 ∧
      (od d (oddAxis W.poly)).eval c₃ = 0 := by
  obtain ⟨j,hj,ej,pj⟩ := W.raw_odd_level 2 le_rfl (by decide) rfl
  obtain ⟨k,hk,ek,pk⟩ := W.raw_odd_level 4 (by decide) (by decide) rfl
  obtain ⟨l,hl,el,pl⟩ := W.raw_odd_level 6 (by decide) le_rfl rfl
  have hjk : j < k := by
    unfold ReferencePhase.rootLevel at hj hk
    omega
  have hkl : k < l := by
    unfold ReferencePhase.rootLevel at hk hl
    omega
  have hroot (i : Fin W.phase.rootCount) (he : (oddAxis W.poly).eval (W.phase.rootEvent i) = 0) :
      (od d (oddAxis W.poly)).eval (coord d (W.phase.rootEvent i)) = 0 := by
    rw [od_eval d (oddAxis_degree_le (natDegree_numeratorPoly_le _))
      (W.phase.rootEvent_pos i), he]
    simp
  cases d
  · simp only [cell,idx,turn,Bool.false_eq_true,↓reduceIte] at hb hu hy hw
    exact ⟨_,_,_,(pj b).2.mpr (by omega),(pj u).1.mpr hu.ge,(pk y).2.mpr (by omega),
      W.middle_le false hk,W.phase.rootEvent_strictMono hkl,(pl w).1.mpr hw.ge,ej,ek,el⟩
  · simp only [cell,idx,turn,↓reduceIte] at hb hu hy hw
    refine ⟨_,_,_,?_,?_,?_,W.middle_le true hk,?_,?_,hroot l el,hroot k ek,hroot j ej⟩
    · exact (inv_lt_inv₀ (W.raw_pos b.rev) (W.phase.rootEvent_pos l)).mpr
        ((pl b.rev).1.mpr (by omega))
    · exact (inv_lt_inv₀ (W.phase.rootEvent_pos l) (W.raw_pos u.rev)).mpr
        ((pl u.rev).2.mpr (by omega))
    · exact (inv_lt_inv₀ (W.raw_pos y.rev) (W.phase.rootEvent_pos k)).mpr
        ((pk y.rev).1.mpr (by omega))
    · exact (inv_lt_inv₀ (W.phase.rootEvent_pos k) (W.phase.rootEvent_pos j)).mpr
        (W.phase.rootEvent_strictMono hjk)
    · exact (inv_lt_inv₀ (W.phase.rootEvent_pos j) (W.raw_pos w.rev)).mpr
        ((pj w.rev).2.mpr (by omega))

end
end SPR.N8.Witness
