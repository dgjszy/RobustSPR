import SPR.N9.Recover115.Use

/-!
# Eliminating the middle root and sixth position in the original two charts
-/
namespace SPR.N9.Recover115
noncomputable section

open SPR.N8 SPR.General Polynomial

/-- The first, fifth and sixth readings give the optimized test for the very
same tail pair used in the eleven-spacing bound. -/
theorem free {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : FreePin.direct d ∨ FreePin.reciprocal d) :
    ∃ (M : FreePin.Layout) (L : Twin.Pair), Fifth115.Required (M.realFifth L) ∧
      (M.realFifth L).allows (M.p-M.ω) (M.q-M.ω) ∧
      (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x) ∧
      (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x) := by
  obtain ⟨M⟩ := h.elim (FreePin.direct_chart R) (FreePin.reciprocal_chart R)
  obtain ⟨T,ht⟩ := M.obtain_tail
  obtain ⟨L,hv,he⟩ := ht.compare
  have hs := (M.realFifth L).exact_test hv (sub_lt_sub_right M.ny M.ω)
    (sub_lt_sub_right M.jp M.ω) (sub_lt_sub_right M.pq M.ω) (M.tail_ratio ht he)
  exact ⟨M,L,Fifth115.required hv (hv.early_cost (M.free_matches L)) _,hs,
    M.total_price L,M.narrow_tail⟩

end
end SPR.N9.Recover115
