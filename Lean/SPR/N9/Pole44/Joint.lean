import SPR.N9.Pole44.Source
import SPR.N9.Pole44.Span
import SPR.N9.Pole44.Extract

/-!
# A common slope and both prices for the two single-end charts
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 Polynomial

/-- Necessary conditions from one chart. No optimizing frequency is fixed. -/
structure Tests (G : Geometry) (σ : ℝ) : Prop extends Start G where
  more : span G < G.m0
  pos : 0 < σ
  lt : σ < 1
  lower : G.g*G.D*(G.m+(1-G.m)/G.k)^2 < G.H*(G.δ+G.V+G.m*G.F*G.ψ σ)
  upper : 27/4*G.g*(1-G.z*G.H)*G.t*G.J*G.δ < G.F*G.H*G.l₀*(1-G.b)*(G.P σ)^3
  raw : G.g*(1-G.z*G.H)*G.t*G.J*G.δ < G.F*G.H*G.l₀*(1-G.b)*(G.k^2*(G.P σ-G.k))
  window : ∀ β : ℝ, 0 < β → β < 1 → 0 < rhs G.v (G.P σ) β ∧
    27/4*((1-G.w)*G.θ*(1+β*G.δ/(G.m*G.F))*(1-β)*(1-β*G.t)^5)*(2-β*G.v)^2 <
      (1-β*G.v)*(rhs G.v (G.P σ) β)^3

theorem Chart.joint (C : Chart) (h : C.row = 7) : ∃ σ : ℝ, Tests C.board.G σ := by
  obtain ⟨L,hL⟩ := C.lowerFactor
  let B := C.stage L hL
  haveI : B.Q.Tight := C.tight hL h
  have A : Input B.Q := B.readings (C.source L hL)
  exact ⟨B.Q.σ,C.board.start,C.refined,B.Q.σp,B.Q.σ1,first B.Q A,second B.Q A,
    raw B.Q A,fun _ h k => test_all B.Q A h k⟩

/-- A single bridge from either actual marked chart. -/
theorem necessary {K : SPR.General.Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : (direct d || reciprocal d) = true) :
    ∃ (G : Geometry) (σ : ℝ), Tests G σ := by
  obtain ⟨C,hc⟩ : ∃ C : Chart, C.row = 7 := (Bool.or_eq_true_iff.mp h).elim
    (direct_chart R) (reciprocal_chart R)
  exact ⟨C.board.G,C.joint hc⟩
end
end SPR.N9.Pole44
