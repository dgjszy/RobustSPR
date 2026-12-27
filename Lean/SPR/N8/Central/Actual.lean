import SPR.N8.Central.First
import SPR.N8.Central.Last
import SPR.N8.Central.Values

/-!
# Extraction of a single physical data set

Remove only the two chosen double zeros in cell three. All sign data
and both chord ratios come from the same member of the witness space.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} (W : Witness K) {o : Bool} {a b u v x y : Fin W.chart.rows}

/-- The two contact pairs and the two removed squares are taken at their actual arguments. -/
theorem actual_spectrum (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y) :
    ∃ A : Data, A.toLayout = place W R h ∧ A.S = View.spectrum K W.poly o false true := by
  let L := place W R h
  let S := View.spectrum K W.poly o false true
  have hstart : startLoss W.chart o = 0 := by simp [startLoss,h.1,h.2.1]
  have hd : S.natDegree ≤ 8 := Nat.le_of_add_right_le (W.spectrum_degree _ _ _)
  have hz (t) (ht : cell W.chart W.left W.right o t = 3) :
      S.eval (W.atNode o t) = 0 := by
    have hh := W.atNode_zero o t
    dsimp only at hh
    rw [ht] at hh
    exact hh
  have hs := h
  obtain ⟨_,_,_,_,_,_,_,ca,cb,cu,cv,cx,_⟩ := hs
  obtain ⟨p₄,hp⟩ := Head.extract (W.ray o false true hstart) hd L.up L.uv (hz u cu) (hz v cv)
  obtain ⟨pa,_,za,_⟩ := W.second_row o a ca
  obtain ⟨pb,_,zb,_⟩ := W.second_row o b cb
  obtain ⟨_,px,_⟩ := W.fourth_row o x cx
  obtain ⟨ht,h₁,h₂,h₃⟩ := actual_values W R h
  refine ⟨⟨L,S,p₄,ev o (evenAxis W.poly),ev o (evenWidth K),hp.top.trans_gt ht,hp,
    first_bound W R h,last_bound W R h,R.four o,W.even_width o,?_,pa,pb,za,zb,px,
    ?_,?_,?_⟩,rfl,rfl⟩
  · intro t ht
    rw [W.even_difference]
    exact W.spectrum_nonneg _ _ _ _ ht
  · rw [hp.top]
    exact h₁.ge
  · rw [hp.top]
    exact h₂.ge
  · obtain ⟨m,he,hs⟩ := h₃
    exact ⟨m,m,he,hs,Or.inl rfl⟩

theorem actual (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y) :
    ∃ A : Data, A.toLayout = place W R h := by
  obtain ⟨A,hA,_⟩ := actual_spectrum W R h
  exact ⟨A,hA⟩

end
end SPR.N8.Central
