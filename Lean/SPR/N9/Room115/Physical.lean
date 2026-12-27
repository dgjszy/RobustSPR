import SPR.N9.Room115.Plain

/-!
# The price without the two terminal gain ratios in both actual directions
-/
namespace SPR.N9.Room115
noncomputable section

open SPR.N8 Polynomial SPR.General Twelve

theorem odd_single (M : Pole44.Chart) (hs : M.row = 6) (L : Twin.Pair) :
    (M.realFifth hs L).OddData (M.ok.physical false) M.zero :=
  ⟨M.pos.le,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem odd_free (M : FreePin.Layout) (L : Twin.Pair) :
    (M.realFifth L).OddData (M.ok.physical false) M.pivot := by
  have he (u : ℝ) : u-M.zero-M.ω = u-M.pivot := by unfold FreePin.Layout.pivot; ring
  refine ⟨M.pivot_pos.le,?_,?_,he _,he _,he _,he _,he _,he _,rfl⟩
  · change -M.ω = M.zero-M.pivot
    unfold FreePin.Layout.pivot
    ring
  · change M.D.z false true 0 = M.pivot
    unfold FreePin.Layout.pivot Terminal.Frame.ω
    ring

structure Shared {D : Frame} (F : D.Fifth) : Prop where
  first : Fifth115.Required F
  actual : F.Budget
  reduced : F.plain + F.reduced < D.initial*(D.h-D.τ)

theorem single {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : Single.direct d ∨ Single.reciprocal d) :
    ∃ (M : Pole44.Chart) (hs : M.row = 6) (L : Twin.Pair),
      Shared (M.realFifth hs L) ∧ M.lower hs L < (M.capture hs L).entry := by
  obtain ⟨M,hs,L,hf,ht⟩ := Fifth115.single R h
  have hq := (odd_single M hs L).first_budget
  exact ⟨M,hs,L,⟨hf,hq, (M.realFifth hs L).main hf.actual hq⟩,ht⟩

theorem free {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : FreePin.direct d ∨ FreePin.reciprocal d) :
    ∃ (M : FreePin.Layout) (L : Twin.Pair), Shared (M.realFifth L) ∧
      (M.realFifth L).allows (M.p-M.ω) (M.q-M.ω) ∧
      (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x) ∧
      (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x) := by
  obtain ⟨M,L,hf,ht⟩ := Recover115.free R h
  have hq := (odd_free M L).first_budget
  exact ⟨M,L,⟨hf,hq,(M.realFifth L).main hf.actual hq⟩,ht⟩

end
end SPR.N9.Room115
