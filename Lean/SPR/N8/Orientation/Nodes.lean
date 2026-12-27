import SPR.N8.Orientation.Spectrum

/-!
# Full physical contacts in either orientation

The new index counts actual positive rows in increasing order. Reversal
changes a cell r to 7-r and exchanges the two odd signs. The source and
the reference use this same reversal, even when an end is omitted.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

namespace View

/-- Original index within the positive block, in oriented order. -/
def idx {m : ℕ} (d : Bool) (i : Fin m) := if d then i.rev else i

/-- Both phase cell numbers are complemented on reversal. -/
def turn (d : Bool) (r : ℕ) := if d then 7-r else r

/-- Weak cell in increasing order in the current orientation. -/
def cell (k : PhaseChart) (p q : ℕ) (d : Bool) (i : Fin k.rows) :=
  turn d (k.cell p q (idx d i))

/-- Actual denominator cell, with the same ordering and reversal. -/
def source (k : PhaseChart) (p q : ℕ) (d : Bool) (i : Fin k.rows) :=
  turn d (k.source p q (idx d i))

theorem turn_even (d : Bool) {r : ℕ} (h : r < 8) :
    quadrantEvenNegative (turn d r) = quadrantEvenNegative r := by
  cases d <;> interval_cases r <;> rfl

theorem turn_odd (d : Bool) {r : ℕ} (h : r < 8) :
    swap d (quadrantOddNegative (turn d r)) = quadrantOddNegative r := by
  cases d <;> interval_cases r <;> rfl

theorem od_signed (d : Bool) {P : ℝ[X]} (hd : P.natDegree ≤ 3)
    {r : ℕ} (hr : r < 8) {t : ℝ} (ht : 0 < t)
    (h : Signed (quadrantOddNegative r) (P.eval t)) :
    Signed (quadrantOddNegative (turn d r)) ((od d P).eval (coord d t)) := by
  rw [od_eval d hd ht]
  cases d
  · exact h
  · have he : quadrantOddNegative (turn true r) = !quadrantOddNegative r := by
      interval_cases r <;> rfl
    rw [he]
    have hs := Signed.pos_mul (by positivity : 0 < t⁻¹ ^ 3) h
    cases hq : quadrantOddNegative r <;> simpa [hq,Signed] using hs

end View

namespace Witness

open View

variable {K : Box 8} (w : Witness K)

/-- Squared frequency of the ith physical contact before reversal. -/
def raw (i : Fin w.chart.rows) := w.rows.node (w.chart.rowIndex i)

/-- Positive squared frequency, in the chosen orientation. -/
def atNode (d : Bool) (i : Fin w.chart.rows) := coord d (w.raw (idx d i))

theorem raw_pos (i : Fin w.chart.rows) : 0 < w.raw i :=
  sq_pos_of_pos (w.rows.physical _ (w.actual.mem i)).1

theorem atNode_pos (d : Bool) (i : Fin w.chart.rows) : 0 < w.atNode d i :=
  coord_pos _ (w.raw_pos _)

theorem raw_mono : StrictMono w.raw :=
  fun i j hij ↦ w.rows.ordered _ (w.actual.mem i) _ (w.actual.mem j)
    (w.chart.rowIndex_strictMono hij)

theorem atNode_mono (d : Bool) : StrictMono (w.atNode d) := by
  cases d
  · exact w.raw_mono
  · intro i j hij
    change (w.raw i.rev)⁻¹ < (w.raw j.rev)⁻¹
    exact (inv_lt_inv₀ (w.raw_pos _) (w.raw_pos _)).mpr
      (w.raw_mono (show j.rev < i.rev by simpa using hij))

theorem raw_cell_lt (i : Fin w.chart.rows) : w.chart.cell w.left w.right i < 8 := by
  have h := (w.actual.toMatches.admissible w.stable w.failed w.cert w.rows w.phase).weak_range i
  rw [w.actual.cells i] at h
  omega

theorem raw_source_lt (i : Fin w.chart.rows) : w.chart.source w.left w.right i < 8 := by
  have h := (w.actual.toMatches.admissible w.stable w.failed w.cert w.rows w.phase).true_range i
  rwa [w.actual.source_eq w.stable w.failed w.cert i] at h

/-- Exact zero at the actual selected oriented corner. -/
theorem atNode_zero (d : Bool) (i : Fin w.chart.rows) :
    let r := cell w.chart w.left w.right d i
    (View.spectrum K w.poly d (quadrantEvenNegative r)
      (quadrantOddNegative r)).eval (w.atNode d i) = 0 := by
  let j := idx d i
  let n := w.chart.rowIndex j
  have hw := (w.rows.physical n (w.actual.mem j)).1
  have hh := w.rows.corner_axes w.stable w.failed w.cert (w.actual.mem j)
  have hp : Segment.pairing (w.rows.denominator n) w.poly (w.rows.frequency n) = 0 := by
    rw [pairing_axes,hh.2.2.2.1,hh.2.2.2.2]
    ring
  dsimp only [atNode,cell]
  rw [spectrum_physical K (natDegree_numeratorPoly_le _) d _ _ (w.raw_pos _),
    turn_even d (w.raw_cell_lt _), turn_odd d (w.raw_cell_lt _),
    ← w.actual.corner w.stable w.failed w.cert j]
  change _ * Segment.pairing (w.rows.denominator n) w.poly
    (Real.sqrt ((w.rows.frequency n)^2)) = 0
  rw [Real.sqrt_sq hw.le,hp,mul_zero]

end Witness
end
end SPR.N8
