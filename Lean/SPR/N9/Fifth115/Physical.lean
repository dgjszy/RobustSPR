import SPR.N9.Fifth115.Floor

/-!
# Both actual reading directions and both orders at the penultimate row
-/
namespace SPR.N9.Fifth115
noncomputable section

open SPR.N8 SPR.General Polynomial Twelve

/-- No common leading coefficient is assumed. All three estimates refer to
the same translated true endpoints. -/
structure Required {D : Frame} (F : D.Fifth) : Prop where
  actual : D.Live
  early : D.FirstPart
  angles : D.Angles
  fixed : F.fifth + F.sixth D.x < D.initial*(D.h-D.τ)*D.bundle D.τ
  free : F.fifth + F.erased < D.initial*(D.h-D.τ)*D.bundle D.τ

theorem required {D : Frame} (h : D.Live) (he : D.FirstPart) (F : D.Fifth) :
    Required F :=
  ⟨h,he,h.angles,F.both h,F.needed h⟩

theorem single {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : Single.direct d ∨ Single.reciprocal d) :
    ∃ (M : Pole44.Chart) (hs : M.row = 6) (L : Twin.Pair),
      Required (M.realFifth hs L) ∧ M.lower hs L < (M.capture hs L).entry := by
  obtain ⟨M,hs⟩ := h.elim (Single.direct_chart R) (Single.reciprocal_chart R)
  obtain ⟨L,hv,hb,_⟩ := M.both_pay hs
  exact ⟨M,hs,L,required hv (hv.early_cost (M.single_matches hs L)) _,hb⟩

theorem free {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : FreePin.direct d ∨ FreePin.reciprocal d) :
    ∃ (M : FreePin.Layout) (L : Twin.Pair), Required (M.realFifth L) ∧
      (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x) ∧
      (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x) := by
  obtain ⟨M⟩ := h.elim (FreePin.direct_chart R) (FreePin.reciprocal_chart R)
  obtain ⟨L,hv,hp⟩ := M.free_origins
  exact ⟨M,L,required hv hp _,M.total_price L,M.narrow_tail⟩

end
end SPR.N9.Fifth115
