import SPR.N8.Orientation.Signs

/-!
# Signs of the actual even endpoints at oriented contacts

The reflected even block has the same sign at the reflected coordinate.
The chosen endpoint and its sign are read separately from the reference
cell and the source cell.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (w : Witness K)

private theorem raw_even_end (i : Fin w.chart.rows) :
    Signed (quadrantEvenNegative (w.chart.source w.left w.right i))
      ((evenEnd K (quadrantEvenNegative (w.chart.cell w.left w.right i))).eval (w.raw i)) := by
  let j := w.chart.rowIndex i
  have hw := (w.rows.physical j (w.actual.mem i)).1
  have ha := w.rows.member j
  have h := w.stable _ ha
  have hf := (w.rows.phase_cells w.stable w.failed w.cert w.phase
    (w.actual.mem i)).2.1.trig_signs_ne_zero
  rw [w.actual.source_eq w.stable w.failed w.cert i] at hf
  have ht := (axis_values_of_phase hw (value_phase h ha.1 _)).1
  have hp := rootAmplitude_pos h (w.rows.frequency j)
  have hh := Signed.pos_mul hp (Signed.of_decide hf.2.2.1 hf.1)
  rw [← ht] at hh
  change Signed _ ((evenAxis (w.rows.denominator (w.chart.rowIndex i))).eval (w.raw i)) at hh
  rwa [w.actual.corner w.stable w.failed w.cert, evenAxis_parityCorner] at hh

theorem actual_even (d : Bool) (i : Fin w.chart.rows) :
    Signed (quadrantEvenNegative (source w.chart w.left w.right d i))
      ((E K d (quadrantEvenNegative (cell w.chart w.left w.right d i))).eval (w.atNode d i)) := by
  rw [source,cell,turn_even d (w.raw_source_lt _),turn_even d (w.raw_cell_lt _)]
  cases d
  · exact w.raw_even_end i
  · let e := quadrantEvenNegative (w.chart.cell w.left w.right i.rev)
    change Signed _ (((evenEnd K e).reflect 4).eval (w.raw i.rev)⁻¹)
    rw [reflected (end_degree K e).1 (w.raw_pos _)]
    exact Signed.pos_mul (pow_pos (inv_pos.mpr (w.raw_pos _)) 4) (w.raw_even_end i.rev)

end
end SPR.N8.Witness
