import SPR.N8.Chord44.Placement

/-!
# From the same five alternating rows to the two spectra

Read the height signs only at the selected endpoints. In particular
the sign at the last point for a change of end comes from source cell 6.
-/

namespace SPR.N8.Chord44

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K) {sw : Bool} {t a b x z : Fin W.chart.rows}

/-- The same polynomials produce the ratios, tangencies and width costs. -/
theorem physical (h : Pattern W.chart W.left W.right sw t a b x z) :
    let R : W.Regular := ⟨h.1,h.2.1⟩
    let V := placement W R h
    (V.b - V.r) * (V.s - V.b) ≤ (V.a - V.r) * (V.s - V.a) →
    ∃ P : Physical, P.toLayout.toBands = V := by
  intro R V ho
  let S := View.spectrum K W.poly false false false
  let U := View.spectrum K W.poly false true false
  refine ⟨⟨⟨V,ho⟩,ev false (evenAxis W.poly),E K false false,ev false (evenWidth K),S,U,
    R.four false,W.even_four false false,E_zero W.stable _ _,W.even_width false,
    W.ray _ _ _ R.low,W.ray _ _ _ R.low,
    Nat.le_of_add_right_le (W.spectrum_degree _ _ _),
    Nat.le_of_add_right_le (W.spectrum_degree _ _ _),
    W.even_difference false false,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals
    obtain ⟨_,_,_,_,_,_,ct,ca,cb,cx,cz,_,sa,sb,_,sz⟩ := h
  · have hh := W.atNode_zero false a
    dsimp only at hh
    rw [ca] at hh
    exact hh
  · have hh := W.atNode_zero false b
    dsimp only at hh
    rw [cb] at hh
    exact hh
  · have hh := W.atNode_zero false t
    dsimp only at hh
    rw [ct] at hh
    exact hh
  · have hh := W.atNode_zero false x
    dsimp only at hh
    rw [cx] at hh
    exact hh
  · have hh := W.atNode_zero false z
    dsimp only at hh
    rw [cz] at hh
    change (if sw then U else S).eval (W.atNode false z) = 0
    cases sw <;> exact hh
  · have hh := W.weak_even false a
    rw [ca] at hh
    exact hh
  · have hh := W.weak_even false b
    rw [cb] at hh
    exact hh
  · have hh := W.actual_even false a
    rw [ca,sa] at hh
    rw [Witness.even_width_value]
    exact hh
  · have hh := W.actual_even false b
    rw [cb,sb] at hh
    rw [Witness.even_width_value]
    exact hh
  · rw [Witness.even_width_value]
    exact W.band_even_zero false 4 true (by decide)
  · intro he
    change sw = true at he
    have hh := W.actual_even false z
    rw [cz,sz,he] at hh
    rw [Witness.even_width_value]
    exact hh

end
end SPR.N8.Chord44
