import SPR.N9.TwoPoles.Budget

/-!
# The exact cap needed by the seven-contact certificate
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

open Shared44

theorem no_tight {L : Twin.Pair} (h : C.Fact L) :
    ¬ (C.stage L h).Q.Tight := by
  intro hT
  let B := C.stage L h
  haveI : B.Q.Tight := hT
  have A : Input B.Q := B.readings (C.source L h)
  apply Pane.refute Pane.Cell.cover (G := C.board.G) (σ := B.Q.σ)
  exact ⟨C.board.start,C.refined,B.Q.σp,B.Q.σ1,first B.Q A,second B.Q A,
    raw B.Q A,fun _ h k => test_all B.Q A h k⟩

theorem quadratic_guard {L : Twin.Pair} (h : C.Fact L) :
    (C.stage L h).Q.e ^ 2 ≤ (C.stage L h).Q.C := by
  have hm := (Single.contact C h).mean_pos
  change 0 < L.m at hm
  have hp := C.Lpos h
  have hz : (L.m-C.s)^2 ≤ L.val C.s := by
    unfold Twin.Pair.val Twin.quad
    linarith only [L.bound hm.le]
  change ((C.s-C.r)*(L.m-C.s)/L.val C.s)^2 ≤ (C.s-C.r)^2/L.val C.s
  field_simp
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

theorem sharp_cap {L : Twin.Pair} (h : C.Fact L) :
    let e := (C.stage L h).Q.e
    let z := cap C.board.G.y C.board.G.j
    z + (z-1)*e ≤ (C.stage L h).Q.C := by
  let z := cap C.board.G.y C.board.G.j
  let e := (C.stage L h).Q.e
  have hz := cap_pos C.board.G.jp C.board.G.yp
  change 0 < z at hz
  have hg := C.quadratic_guard h
  change e^2 ≤ _ at hg
  change z+(z-1)*e ≤ _
  by_contra! hv
  change _ < z+(z-1)*e at hv
  have hn : 0 < (e+1)*(z-e) := by linarith only [hg,hv]
  rcases mul_pos_iff.mp hn with hs|hs
  · exact C.no_tight h ⟨by change -1 < e; linarith only [hs.1], sub_pos.mp hs.2, hv⟩
  · linarith only [hz,hs.1,hs.2]

end
end SPR.N9.Pole44.Chart
