import SPR.N9.FifthCut.Join
import SPR.N9.FinalFive.Three

/-!
# Reduced tests involving only early roots in the two one-ended families
-/
namespace SPR.N9.FinalFive
noncomputable section

open SPR.N8 SPR.General Polynomial

/-- Each one-ended disjunct includes its original readings. In the additional
scalar tests the late roots and both v and x have disappeared. -/
theorem early_cases (hf : ¬ SPR.General.P 9) :
    Nonempty (Limit.Model Limit.last) ∨
    (∃ (M : Pole44.Chart) (P L : Twin.Pair) (h : M.Early P L),
      (M.realFifth h.joint.index L).possible M.cut) ∨
    (∃ (M : FreePin.Layout) (L : Twin.Pair), TwoMarks M L ∧
      (M.moved L).window*(M.realFifth L).innerTest < 1) := by
  rcases necessary hf with h | ⟨M,P,L,h⟩ | ⟨M,L,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨M,P,L,h,h.possible⟩)
  · exact Or.inr (Or.inr ⟨M,L,h,M.initial_test L h.account⟩)

end
end SPR.N9.FinalFive
