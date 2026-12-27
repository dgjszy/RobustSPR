import SPR.N8.Reverse567.Crossing
import SPR.N8.Reverse567.LastGap
import SPR.N8.Reverse567.OddFloor
import SPR.N8.Reverse567.TrueWidth
import SPR.N8.Shared44.Catalogue
import SPR.N8.Obstruction.System

/-!
# The surviving negative reading and four direct readings

The projection is necessary only. The five-word finite equivalence uses
actual systems on the original chart, including the repeated direct label.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open General

/-- Simultaneous restrictions at one pivot for the physical negative word. -/
structure Reduced (B : Frame) (w : ℝ) : Prop where
  data : B.Data
  curvature : B.Curved
  coeff : B.Coefficients
  pivot : B.Pivot w
  prefixBound : B.ρ * B.π < B.α * B.i
  upper : 1 < B.U B.u → B.G ≤ B.price B.s
  gain : ∀ t, B.u < t → B.G < B.price w * B.U t
  intercept : 1 / (B.γ-w) < B.valueAt w B.γ
  separation : B.n-B.γ < B.l-B.δ
  oddLower : ∀ t, w < t → B.oddFloor w t < B.oddRatio w t
  spread : max ((B.x-w)*(B.x-B.v)/(B.n-B.v+(B.x-w))) (B.x-B.v-w) < B.δ-B.n
  terminal : B.SquareBound w
  crossing : B.Cross w

/-- Assembly from a single reciprocal witness. -/
theorem reduced {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ QuarticCost.negative) :
    ∃ B : Frame, Mapped W B ∧ ∃ w, Reduced B w := by
  obtain ⟨B,H,hc',M⟩ := physical W hn hc
  obtain ⟨m,hm⟩ := M.2
  have C := hm.coefficients H
  obtain ⟨w,P⟩ := B.existsPivot
  exact ⟨B,M,w,H,hc',C,P,H.prefix,H.sPrice,fun _ ht => H.gain P ht,
    H.intercept P hc',H.lastGap P hc',fun _ ht => H.oddFloor P C ht,H.distance P C,
    H.terminalBound P hc',H.cross P C hc'⟩

/-- Check the orientation as well as the cuts against the physical contact words. -/
theorem words :
    PhaseChart.negative.word 3 7 = [1,1,2,3,4,4,5,6,7] ∧
    PhaseChart.positive.word 2 6 = [0,1,2,3,3,4,5,6,6] ∧
    PhaseChart.positive.word 3 6 = [0,1,1,3,3,4,5,6,6] ∧
    PhaseChart.positive.word 4 6 = [0,1,1,2,3,4,5,6,6] ∧
    PhaseChart.positive.word 4 8 = [0,1,1,2,3,4,4,5,6] := by decide +kernel

/-- Inclusion in the earlier actual finite system. -/
theorem old :
    (3,7) ∈ negativeCuts ∧
    ∀ c ∈ ([(2,6),(3,6),(4,6),(4,8)] : List (ℕ × ℕ)), c ∈ repeatedCuts := by
  constructor
  · decide +kernel
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide +kernel

end
end SPR.N8.Reverse567
