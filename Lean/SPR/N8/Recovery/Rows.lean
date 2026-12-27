import SPR.N8.Boundary.Comparisons

/-!
# Uniform notation for the nine moving physical contacts

The actual denominators remain on the same two parity ends at each
index. Only the positions, the heights and the polynomial coefficients
vary along the selected sequence.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (u : Run K)

/-- The retained cuts describe each separate strict layer. -/
theorem live (n : ℕ) :
    PhaseChart.Realizes (u.s n).witness.rows (u.s n).witness.phase .positive
      u.cuts.1 u.cuts.2 := by
  rw [← u.repeated n]
  exact (u.s n).witness.positive_chart (u.chart n)

/-- Squared frequencies in the translated coordinate. -/
def point (n : ℕ) := (u.s n).witness.rows.node

/-- The physical height multiplier before any row rescaling. -/
def height (n : ℕ) := (u.s n).witness.rows.height

/-- The reference phase cell at the given position. -/
def digit (j : Fin 9) := PhaseChart.positive.cell u.cuts.1 u.cuts.2 j

/-- Actual even corner at row j. -/
def sideE (j : Fin 9) := quadrantEvenNegative (u.digit j)

/-- Actual odd corner at row j. -/
def sideH (j : Fin 9) := quadrantOddNegative (u.digit j)

theorem point_pos (n : ℕ) (j : Fin 9) : 0 < u.point n j :=
  ((u.live n).physical_pos j).1

theorem point_mono (n : ℕ) : StrictMono (u.point n) := (u.live n).node_mono

theorem height_sign (n : ℕ) (j : Fin 9) : 0 < (-1 : ℝ)^(8-j.val) * u.height n j := by
  have h := (u.s n).witness.rows.physical j ((u.live n).all_mem j)
  have hp : 0 < (u.s n).witness.rows.orientation := (u.live n).sign
  exact pos_of_mul_pos_right h.2.2.1 hp.le

theorem selected (n : ℕ) (j : Fin 9) :
    (u.s n).witness.rows.denominator j =
      parityCorner (u.s n).source (u.sideE j) (u.sideH j) := by
  have h := (u.live n).corner (u.s n).witness.stable (u.s n).witness.failed
    (u.s n).witness.cert j
  have he : PhaseChart.positive.rowIndex j = j := Fin.ext (Nat.zero_add _)
  rwa [he] at h

theorem readings (n : ℕ) (j : Fin 9) :
    let t := u.point n j
    let s := u.s n
    (evenEnd s.source (u.sideE j)).eval t =
      -t * (oddAxis s.weak).eval t * u.height n j ∧
    (oddEnd s.source (u.sideH j)).eval t =
      (evenAxis s.weak).eval t * u.height n j := by
  have h := (u.s n).witness.rows.corner_axes (u.s n).witness.stable (u.s n).witness.failed
    (u.s n).witness.cert ((u.live n).all_mem j)
  dsimp only at h
  rw [u.selected,evenAxis_parityCorner,oddAxis_parityCorner] at h
  exact h.2.2.2

theorem contact (n : ℕ) (j : Fin 9) :
    let t := u.point n j
    let s := u.s n
    (evenAxis s.weak).eval t * (evenEnd s.source (u.sideE j)).eval t +
      t * (oddAxis s.weak).eval t * (oddEnd s.source (u.sideH j)).eval t = 0 := by
  dsimp only
  rw [(u.readings n j).1,(u.readings n j).2]
  ring

end
end SPR.N8.Shift.Run
