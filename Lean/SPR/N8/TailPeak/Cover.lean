import SPR.N8.TailPeak.TestSlow
import SPR.N8.TailPeak.TestWide
import SPR.N8.TailPeak.TestOne

/-!
# Coverage of the coefficient checks
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

def Valid (k : Mode) (s : Span) :=
  checked (box k s) (small k 0) = true ∧ checked (box k s) (small k 1) = true ∧
  checked (box k s) (small k 2) = true ∧ checked (box k s) (large k) = true

theorem cover (k : Mode) {y : ℝ} (hy : 0 ≤ y) (hh : y < 1) :
    ∃ s, s.Has y ∧ Valid k s := by
  cases k
  · rcases lt_or_ge y (1/3) with h|h
    · refine ⟨⟨0,1,3⟩,?_,slow0_0,slow0_1,slow0_2,slow0_3⟩
      norm_num [Span.Has]; constructor <;> linarith
    rcases lt_or_ge y (1/2) with g|g
    · refine ⟨⟨2,3,6⟩,?_,slow1_0,slow1_1,slow1_2,slow1_3⟩
      norm_num [Span.Has]; constructor <;> linarith
    · refine ⟨⟨1,2,2⟩,?_,slow2_0,slow2_1,slow2_2,slow2_3⟩
      norm_num [Span.Has]; constructor <;> linarith
  · rcases lt_or_ge y (10/24) with h0|h0
    · refine ⟨⟨0,10,24⟩,?_,wide0_0,wide0_1,wide0_2,wide0_3⟩
      norm_num [Span.Has]; constructor <;> linarith
    rcases lt_or_ge y (11/24) with h1|h1
    · refine ⟨⟨10,11,24⟩,?_,wide1_0,wide1_1,wide1_2,wide1_3⟩
      norm_num [Span.Has]; constructor <;> linarith
    rcases lt_or_ge y (12/24) with h2|h2
    · refine ⟨⟨11,12,24⟩,?_,wide2_0,wide2_1,wide2_2,wide2_3⟩
      norm_num [Span.Has]; constructor <;> linarith
    rcases lt_or_ge y (14/24) with h3|h3
    · refine ⟨⟨12,14,24⟩,?_,wide3_0,wide3_1,wide3_2,wide3_3⟩
      norm_num [Span.Has]; constructor <;> linarith
    · refine ⟨⟨14,24,24⟩,?_,wide4_0,wide4_1,wide4_2,wide4_3⟩
      norm_num [Span.Has]; constructor <;> linarith
  · exact ⟨unit,by simpa [Span.Has,unit] using And.intro hy hh,narrow0,narrow1,narrow2,narrow3⟩

theorem regions {k : Mode} {x y o w : ℝ} (hx : (interval k).Has x)
    (hy : 0 ≤ y) (hy' : y < 1) (ho : 0 ≤ o) (ho' : o < 1)
    (hw : 0 ≤ w) (hw' : w < 1) :
    (∀ i : Fin 3, 0 ≤ low k i x y o w) ∧ 0 ≤ high k x y w := by
  obtain ⟨s,hs,h₀,h₁,h₂,h₃⟩ := cover k hy hy'
  have ht : Inside (box k s) ⟨x,y,o,w⟩ :=
    ⟨hx,hs,by simpa [Span.Has,box,unit] using And.intro ho ho',
      by simpa [Span.Has,box,unit] using And.intro hw hw'⟩
  constructor
  · intro i
    fin_cases i
    · cases k <;> exact checked_spec ht h₀
    · cases k <;> exact checked_spec ht h₁
    · cases k <;> exact checked_spec ht h₂
  · cases k <;> exact checked_spec ht h₃

end Test

end
end SPR.N8.TailPeak
