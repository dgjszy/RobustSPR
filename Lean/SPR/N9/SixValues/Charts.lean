import SPR.N9.SixValues.Signs
import SPR.N9.CubicCut.Actual

/-!
# Eight common readings on both orientations of both one-ended families

The data below are projected from the charts already used in the nonlinear
tests. Nothing is chosen independently of the actual first and final pins.
-/
namespace SPR.N9
noncomputable section
open SixValues Shift Polynomial SPR.General SPR.N8

/-- The fourth mark is the remaining cell-three observation. -/
def Pole44.Chart.minorRows (M : Pole44.Chart) (h : M.row = 6) : SixValues.Rows M.D where
  ok := M.ok
  pos := M.lop
  first := M.one
  second := M.two
  third := M.twoH
  cell := 3
  branch := Or.inl rfl
  fourth := M.three
  fifth := M.four
  sixth := M.five
  middle := Sum.inl (h ▸ M.penult)
  last := M.sevenH

/-- The fourth and fifth marks read the same endpoint on opposite sides
of its third true root. The final pin is the later of the two terminal pins. -/
def FreePin.Layout.minorRows (M : FreePin.Layout) : SixValues.Rows M.D where
  ok := M.ok
  pos := M.toFrame.lop
  first := M.first
  second := M.low
  third := M.high
  cell := 4
  branch := Or.inr rfl
  fourth := M.four
  fifth := M.fourH
  sixth := M.five
  middle := Sum.inr M.six
  last := M.sevenH

namespace FinalFive

/-- Keep all the earlier exact tests on the same selected chart. -/
theorem marked_cases (hf : ¬ SPR.General.P 9) :
    Nonempty (Limit.Model Limit.last) ∨
    (∃ (M : Pole44.Chart) (P L : Twin.Pair) (h : M.Early P L),
      (M.minorRows h.joint.index).Tests ∧
      (M.realFifth h.joint.index L).fifthSigns M.cut ∧
      (M.realFifth h.joint.index L).fifthSigns M.h) ∨
    (∃ (M : FreePin.Layout) (L : Twin.Pair), TwoMarks M L ∧ M.minorRows.Tests ∧
      (M.realFifth L).fifthSigns (M.h-M.ω) ∧ (M.realFifth L).outerSigns ∧
      (M.realFifth L).sixthSigns (M.p-M.ω) (M.q-M.ω)) := by
  rcases actual_cases hf with h | ⟨M,P,L,h,he⟩ | ⟨M,L,h,he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨M,P,L,h,Rows.tests _,he⟩)
  · exact Or.inr (Or.inr ⟨M,L,h,Rows.tests _,he⟩)

end FinalFive
end
end SPR.N9
