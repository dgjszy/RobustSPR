import SPR.N8.Chord.Readings

/-!
# From the same five alternating rows to the two spectra

Read the height signs only at the selected endpoints. In particular
the sign at the last point for a change of end comes from source cell 6.
-/

namespace SPR.N8.Back

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K) {sw : Bool} {t a b x z : Fin W.chart.rows}

/-- The same polynomials produce the ratios, tangencies and width costs. -/
theorem physical (h : Pattern W.chart W.left W.right sw t a b x z) :
    ∃ P : Physical, P.switched = sw := by
  have R : W.Regular := ⟨h.1,h.2.1⟩
  have hp := measured W R h
  let V := placement W R h
  let S := View.spectrum K W.poly true false false
  let U := View.spectrum K W.poly true true false
  refine ⟨⟨V,ev true (evenAxis W.poly),E K true false,ev true (evenWidth K),S,U,hp,
    R.four true,W.even_four true false,E_zero W.stable _ _,W.even_width true,?_,
    W.ray _ _ _ R.high,W.ray _ _ _ R.high,
    Nat.le_of_add_right_le (W.spectrum_degree _ _ _),
    Nat.le_of_add_right_le (W.spectrum_degree _ _ _),
    W.even_difference true false,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp only [ev,↓reduceIte,coeff_reflect,revAt_zero]
    exact coeff_eq_zero_of_natDegree_lt ((evenWidth_degree K).trans_lt (by decide))
  all_goals
    obtain ⟨_,_,_,_,_,_,ct,ca,cb,cx,cz,_,sa,sb,_,sz⟩ := h
  · have hh := W.atNode_zero true a
    dsimp only at hh
    rw [ca] at hh
    exact hh
  · have hh := W.atNode_zero true b
    dsimp only at hh
    rw [cb] at hh
    exact hh
  · have hh := W.atNode_zero true t
    dsimp only at hh
    rw [ct] at hh
    exact hh
  · have hh := W.atNode_zero true x
    dsimp only at hh
    rw [cx] at hh
    exact hh
  · have hh := W.atNode_zero true z
    dsimp only at hh
    rw [cz] at hh
    change (if sw then U else S).eval (W.atNode true z) = 0
    cases sw <;> exact hh
  · have hh := W.weak_even true a
    rw [ca] at hh
    exact hh
  · have hh := W.weak_even true b
    rw [cb] at hh
    exact hh
  · have hh := W.actual_even true a
    rw [ca,sa] at hh
    rw [Witness.even_width_value]
    exact hh
  · have hh := W.actual_even true b
    rw [cb,sb] at hh
    rw [Witness.even_width_value]
    exact hh
  · rw [Witness.even_width_value]
    exact W.band_even_zero true 4 true (by decide)
  · intro he
    change sw = true at he
    have hh := W.actual_even true z
    rw [cz,sz,he] at hh
    rw [Witness.even_width_value]
    exact hh

end
end SPR.N8.Back
