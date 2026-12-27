import SPR.N8.Boundary.Layer

/-!
# Each parity selects both endpoints on the positive rows

This check uses just the two thresholds. It does not rely on the
additional word exclusions or even on the corner-capacity filter.
The two parity choices need not occur at the same position.
-/

namespace SPR.N8

open Polynomial SPR.General

namespace PhaseChart

/-- The even and odd endpoints used by a cell in one chart. -/
def side (k : PhaseChart) (p q : ℕ) (even : Bool) (i : Fin k.rows) :=
  if even then quadrantEvenNegative (k.cell p q i) else quadrantOddNegative (k.cell p q i)

/-- Each value of each side occurs in the positive part of the chart. -/
def covers (k : PhaseChart) (p q : ℕ) :=
  ∀ e o : Bool, ∃ i : Fin k.rows, k.side p q e i = o

instance (k : PhaseChart) (p q : ℕ) : Decidable (k.covers p q) := by
  unfold covers
  infer_instance

set_option maxHeartbeats 3000000 in
-- Evaluate the five charts and all pairs of thresholds in the kernel.
theorem coverage (k : PhaseChart) :
    ∀ p q : Fin 10, k.Legal p q → k.covers p q := by
  cases k <;> decide +kernel

end PhaseChart

theorem Witness.covers {K : Box 8} (W : Witness K) :
    W.chart.covers W.left W.right := by
  have h := W.actual.legal
  have hn : W.chart.rows ≤ 9 := by cases W.chart <;> decide
  have hq : W.right < 10 := Nat.lt_succ_of_le (h.2.1.trans hn)
  exact W.chart.coverage ⟨_,lt_of_le_of_lt h.1 hq⟩ ⟨_,hq⟩ h

end SPR.N8
