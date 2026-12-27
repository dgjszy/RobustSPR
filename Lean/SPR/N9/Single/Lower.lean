import SPR.N9.Single.Extract

/-!
# The early seven contacts determine the direction of the product bound
-/
namespace SPR.N9.Single
noncomputable section

open Pole44 SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44

theorem tests (C : Pole44.Chart) {L : SPR.N8.Twin.Pair} (hL : C.Fact L)
    (h : 2*L.m*C.h*C.j < L.p*(C.h+C.j)) : ∃ σ : ℝ, Tests C.board.G σ := by
  let B := C.stage L hL
  haveI : B.Q.Tight := B.tight h
  have A : Input B.Q := B.readings (C.source L hL)
  exact ⟨B.Q.σ,C.board.start,C.refined,B.Q.σp,B.Q.σ1,first B.Q A,second B.Q A,
    raw B.Q A,fun _ h k => test_all B.Q A h k⟩

end
end SPR.N9.Single
