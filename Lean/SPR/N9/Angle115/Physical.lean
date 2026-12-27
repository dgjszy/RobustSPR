import SPR.N9.Angle115.Both

/-!
# Keeping each pair of angles on the same true chart
-/
namespace SPR.N9.Angle115
noncomputable section

open SPR.N8 SPR.General Polynomial

theorem single {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : Single.direct d ∨ Single.reciprocal d) :
    ∃ (M : Pole44.Chart) (L U : Twin.Pair) (j : M.Joint L),
      (M.capture j.index U).Angles ∧ (M.capture j.index U).Live ∧
      M.τ + M.x + M.y - M.m < 2*U.m := by
  obtain ⟨M,L,j⟩ := Pole44.Chart.joint_of_realization R h
  obtain ⟨U,hv,_⟩ := M.real_live j.index
  exact ⟨M,L,U,j,hv.angles,hv,M.shifted_bound hv⟩

theorem free {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : FreePin.direct d ∨ FreePin.reciprocal d) :
    ∃ (M : FreePin.Layout) (L : Twin.Pair), M.Front ∧ (M.moved L).Angles ∧
      (M.moved L).Live ∧ (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x) ∧
      (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x) := by
  obtain ⟨M,hf,ht⟩ := FreePin.Layout.front_and_back R h
  obtain ⟨T,hT⟩ := M.obtain_tail
  obtain ⟨L,hv,_⟩ := hT.compare
  exact ⟨M,L,hf,hv.angles,hv,M.total_price L,ht⟩

end
end SPR.N9.Angle115
