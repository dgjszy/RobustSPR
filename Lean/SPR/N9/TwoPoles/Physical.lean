import SPR.N9.TwoPoles.Distance

/-!
# Both late budgets from the same first-loss layout
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

open SPR.General Polynomial

/-- No order is imposed on j and ν. The original second-to-last row still has index 6. -/
structure Joint (L : Twin.Pair) : Prop where
  actual : C.Fact L
  index : C.row = 6
  radius : L.val C.r * (1/(C.y-C.r)+1/(C.j-C.r)) ≤ 2*(L.m-C.r)
  weak :
    C.lossD C.h * (C.headPrice C.h * C.post C.h) <
      C.lossD C.l * (C.headPrice C.l * C.post C.l)
  gap : C.distance C.nearest < (C.h-C.y)/(C.nearest-C.y)
  upper : C.nearest+C.τ < 2*C.h
  near : C.p < 2*C.j-C.y

theorem joint_of_six (hi : C.row = 6) : ∃ L, C.Joint L := by
  obtain ⟨L,h⟩ := C.lowerFactor
  exact ⟨L,h,hi,C.strong_harmonic h,C.late_budget h,C.distance_bound h,C.front_shift h,
    (Single.bounds C h).2⟩

/-- Apply first the physical chart transformation, then both strict comparisons. -/
theorem joint_of_realization {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : Single.direct d ∨ Single.reciprocal d) :
    ∃ (M : Chart) (L : Twin.Pair), M.Joint L := by
  obtain ⟨M,hm⟩ := h.elim (Single.direct_chart R) (Single.reciprocal_chart R)
  exact ⟨M,M.joint_of_six hm⟩

end
end SPR.N9.Pole44.Chart
