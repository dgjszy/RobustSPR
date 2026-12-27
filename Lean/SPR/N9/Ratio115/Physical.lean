import SPR.N9.Ratio115.SquareTest

/-!
# Physical readings with the fourth and fifth prices restricted simultaneously
-/
namespace SPR.N9.Ratio115
noncomputable section

open SPR.N8 SPR.General Polynomial Twelve

/-- Both pairs admit the same short estimate. The shape factor is the
actual (v−r)(v−s)/((v−c)(v−ξ)), with no lower-branch hypothesis. -/
structure Short {D : Frame} (F : D.Fifth) : Prop where
  account : Room115.Shared F
  common : D.window*(F.clip + F.reduced/Frame.Fifth.unit (D := D)) < 1

theorem single {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : Single.direct d ∨ Single.reciprocal d) :
    ∃ (M : Pole44.Chart) (hs : M.row = 6) (L : Twin.Pair),
      Short (M.realFifth hs L) ∧ M.lower hs L < (M.capture hs L).entry := by
  obtain ⟨M,hs,L,hf,ht⟩ := Room115.single R h
  exact ⟨M,hs,L,⟨hf,(M.realFifth hs L).universal_window hf.first.actual hf.actual⟩,ht⟩

structure Tail {D : Frame} (F : D.Fifth) (p q : ℝ) : Prop where
  initial : Short F
  exactCharge : F.allows p q
  first : F.clip/D.mass + D.window*D.latePenalty*F.carry q < 1
  second : D.window*(F.clip + D.latePenalty*F.carry q) < 1
  third : D.window*F.test q < 1

/-- The same chart can be used with the monic width constraint. -/
theorem of_layout (M : FreePin.Layout) :
    ∃ L : Twin.Pair,
      Tail (M.realFifth L) (M.p-M.ω) (M.q-M.ω) ∧
      (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x) ∧
      (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x) := by
  obtain ⟨T,ht⟩ := M.obtain_tail
  obtain ⟨L,hv,he⟩ := ht.compare
  let F := M.realFifth L
  have b := (Room115.odd_free M L).first_budget
  have hn := sub_lt_sub_right M.ny M.ω
  have hj := sub_lt_sub_right M.jp M.ω
  have hp := sub_lt_sub_right M.pq M.ω
  have hs := M.tail_ratio ht he
  have hc := Fifth115.required hv (hv.early_cost (M.free_matches L)) F
  have hh : Room115.Shared F := ⟨hc,b,F.main hv b⟩
  exact ⟨L,⟨⟨hh,F.universal_window hv b⟩,F.exact_test hv hn hj hp hs,
    F.ratio_full hv b hn hj hp hs,F.free_window hv b hn hj hp hs,
    F.scalar hv b hn hj hp hs⟩,M.total_price L,M.narrow_tail⟩

theorem free {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : FreePin.direct d ∨ FreePin.reciprocal d) :
    ∃ (M : FreePin.Layout) (L : Twin.Pair),
      Tail (M.realFifth L) (M.p-M.ω) (M.q-M.ω) ∧
      (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x) ∧
      (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x) := by
  obtain ⟨M⟩ := h.elim (FreePin.direct_chart R) (FreePin.reciprocal_chart R)
  exact ⟨M,of_layout M⟩

end
end SPR.N9.Ratio115
