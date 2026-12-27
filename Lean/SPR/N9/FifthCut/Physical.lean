import SPR.N9.FifthCut.Erased

/-!
# The same test on each of the two orientations with a single last mark
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.General Polynomial
variable (C : Chart)

theorem Early.possible {C : Chart} {P L : Twin.Pair} (h : C.Early P L) :
    (C.realFifth h.joint.index L).possible C.cut :=
  (C.realFifth h.joint.index L).eliminate h.short.account.actual C.su C.ξs h.height.1 h.price

theorem initial_test {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : Single.direct d ∨ Single.reciprocal d) :
    ∃ (M : Chart) (P L : Twin.Pair) (hc : M.Early P L),
      (M.realFifth hc.joint.index L).possible M.cut := by
  obtain ⟨M,i⟩ := h.elim (Single.direct_chart R) (Single.reciprocal_chart R)
  obtain ⟨P,L,he⟩ := M.short_test i
  exact ⟨M,P,L,he,he.possible⟩

end
end SPR.N9.Pole44.Chart
