import SPR.N9.FinalFive.Cases
import SPR.N9.Trim115.Ask
import SPR.N9.Split.Close

/-!
# Sufficient static tests for the three surviving families
-/
namespace SPR.N9.FinalFive
noncomputable section

open SPR.N8 SPR.General Polynomial

/-- The fourth and fifth terms and both terminal conditions refer to one layout. -/
structure TwoMarks (M : FreePin.Layout) (L : Twin.Pair) : Prop where
  front : M.Front
  account : Ratio115.Tail (M.realFifth L) (M.p-M.ω) (M.q-M.ω)
  price : (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x)
  narrow : (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x)
  roots :
    let D := M.moved L
    (1+(D.s-D.r)*D.levy (M.p-M.ω) (M.q-M.ω))*D.firstPart D.r < D.firstPart D.s

/-- This implication uses the previous exact trichotomy only in the forward
direction. Static data alone have not been shown to realize a failed box. -/
theorem necessary (hf : ¬ SPR.General.P 9) :
    Nonempty (Limit.Model Limit.last) ∨
    (∃ (M : Pole44.Chart) (P L : Twin.Pair), M.Early P L) ∨
    (∃ (M : FreePin.Layout) (L : Twin.Pair), TwoMarks M L) := by
  rcases trichotomy.mp hf with h | ⟨K,g,d,_,h,⟨R⟩⟩ | ⟨K,g,d,_,h,⟨R⟩⟩
  · exact Or.inl h.model
  · obtain ⟨M,i⟩ := Or.elim h (Single.direct_chart R) (Single.reciprocal_chart R)
    exact Or.inr (Or.inl ⟨M,M.short_test i⟩)
  obtain ⟨M,L,ha,hp,hn⟩ := Ratio115.free R h
  exact Or.inr (Or.inr ⟨M,L,M.front,ha,hp,hn,M.root_levy L⟩)

end
end SPR.N9.FinalFive
