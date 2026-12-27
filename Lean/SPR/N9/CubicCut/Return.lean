import SPR.N9.CubicCut.Double

/-!
# Joint finite signs on the two physical branches
-/
namespace SPR.N9.FinalFive
noncomputable section

open SPR.N8 SPR.General Polynomial Terminal

theorem free_signs {M : FreePin.Layout} {L : Twin.Pair} (h : TwoMarks M L) :
    (M.realFifth L).outerSigns ∧
      (M.realFifth L).sixthSigns (M.p-M.ω) (M.q-M.ω) := by
  have hx : M.ξ < M.s := sub_lt_sub_right
    (M.ok.after false false 1 4 (by decide) (by decide) (by decide) (by decide)) _
  have hs : M.s < M.K := M.su.trans (M.ui.trans M.iK)
  have he := h.account.initial.account.first
  exact ⟨((M.realFifth L).outer_iff he.early (sub_lt_sub_right hs M.ω)
    (sub_lt_sub_right hx M.ω)).mp (M.initial_test L h.account),
    ((M.realFifth L).sixth_iff he.actual (sub_lt_sub_right M.ny M.ω)
      (sub_lt_sub_right M.jp M.ω) (sub_lt_sub_right M.pq M.ω)).mp h.account.exactCharge⟩

/-- The scalar additions to the two one-ended branches use only rational
operations, products, and order tests in the original real variables. -/
theorem finite_cases (hf : ¬ SPR.General.P 9) :
    Nonempty (Limit.Model Limit.last) ∨
    (∃ (M : Pole44.Chart) (P L : Twin.Pair) (h : M.Early P L),
      (M.realFifth h.joint.index L).fifthSigns M.cut) ∨
    (∃ (M : FreePin.Layout) (L : Twin.Pair), TwoMarks M L ∧
      (M.realFifth L).outerSigns ∧
      (M.realFifth L).sixthSigns (M.p-M.ω) (M.q-M.ω)) := by
  rcases necessary hf with h | ⟨M,P,L,h⟩ | ⟨M,L,h⟩
  · exact Or.inl h
  · have hb := h.short.account.actual
    have he := (M.realFifth h.joint.index L).fifth_iff hb M.su h.height.1
    exact Or.inr (Or.inl ⟨M,P,L,h,he.mp h.possible⟩)
  · exact Or.inr (Or.inr ⟨M,L,h,free_signs h⟩)

end
end SPR.N9.FinalFive
