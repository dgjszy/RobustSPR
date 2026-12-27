import SPR.N9.Limit.Select
import SPR.N9.Return.Close

/-!
# No large jump in a surviving positive pattern
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

def small (p : Pattern) : Bool :=
  (p.chart != Chart.positive) || (p.cell 0 ≤ 1 && 7 ≤ p.cell 9 &&
    (List.range 9).all fun i ↦ decide (p.cell (i+1) ≤ p.cell i + 2))

set_option maxHeartbeats 12000000 in
-- Evaluate the combined exclusion once, including the two rational window tests.
theorem table : Return.exclusion.remaining.all small = true := by decide +kernel

namespace Run

variable (u : Run K b)

theorem gaps : u.d.cell 0 ≤ 1 ∧ 7 ≤ u.d.cell 9 ∧
    ∀ i : Fin 9, u.d.cell i.succ ≤ u.d.cell i.castSucc + 2 := by
  have h := List.all_eq_true.mp table u.d (u.mem _)
  have ht : (u.d.cell 0 ≤ 1 ∧ 7 ≤ u.d.cell 9) ∧
      ∀ i : ℕ, i < 9 → u.d.cell (i+1) ≤ u.d.cell i + 2 := by
    simpa [small,u.positive,List.all_eq_true] using h
  exact ⟨ht.1.1,ht.1.2,fun i ↦ ht.2 i i.isLt⟩

theorem cell_mono : Monotone (fun i : Fin 10 ↦ u.d.cell i) := by
  intro i j hij
  have h := (u.s 0).R
  have hm := (h.mode.ordered h.ref h.phase).mono hij
  rw [h.slots,h.slots,u.repeats] at hm
  exact hm

end Run
end
end SPR.N9.Limit

