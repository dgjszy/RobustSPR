import SPR.N8.Grid33.Read

/-!
# Specializing the parity and the two sign words
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


variable {K : Box 8} {u : Shift.Run K}

/-- The third contact is the only change of corner. -/
structure Rows (g : u.Grid) : Prop where
  z : Row u false false false (g.x 0)
  a : Row u true false true (g.x 1)
  w : Row u false true true (g.x 3)
  v : Row u false true false (g.x 4)
  x : Row u false false true (g.x 5)
  y : Row u true false false (g.x 6)
  p : Row u true true true (g.x 7)
  q : Row u true true false (g.x 8)
  b : u.cuts = (3,6) → Row u true false false (g.x 2)
  B : u.cuts = (2,6) → Row u true true false (g.x 2)

/-- Recover all row conditions with no further choice of contacts. -/
theorem rows (g : u.Grid) (hc : pair u.cuts) : Rows g := by
  constructor
  · apply row g 0 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · apply row g 1 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · apply row g 3 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · apply row g 4 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · apply row g 5 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · apply row g 6 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · apply row g 7 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · apply row g 8 <;> rcases hc with hh|hh <;>
      simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · intro hh
    apply row g 2 <;> simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide
  · intro hh
    apply row g 2 <;> simp only [Shift.Run.sideE,Shift.Run.sideH,Shift.Run.digit,hh] <;> decide

end
end SPR.N8.Grid33
