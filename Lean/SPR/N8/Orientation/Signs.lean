import SPR.N8.Orientation.Nodes

/-!
# Weak and actual odd signs on oriented rows

Strict signs follow from the true source and weak phase cells. At the
middle odd band the two endpoints occur in opposite order on reversal.
The comparison uses the endpoint selected by the row before moving to
the later, unselected one.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (w : Witness K)

private theorem raw_odd (i : Fin w.chart.rows) :
    Signed (quadrantOddNegative (w.chart.cell w.left w.right i))
      ((oddAxis w.poly).eval (w.raw i)) := by
  have hh := (w.actual.signed_axes w.stable w.failed w.cert i).2
  unfold comparisonOdd at hh
  split_ifs at hh
  · exact hh
  · rw [eval_mul, eval_X] at hh
    have hp := w.raw_pos i
    unfold Signed at hh ⊢
    split_ifs at hh ⊢
    · exact neg_of_mul_neg_right hh hp.le
    · exact pos_of_mul_pos_right hh hp.le

private theorem raw_end (i : Fin w.chart.rows) :
    Signed (quadrantOddNegative (w.chart.source w.left w.right i))
      ((oddEnd K (quadrantOddNegative (w.chart.cell w.left w.right i))).eval (w.raw i)) := by
  let j := w.chart.rowIndex i
  have hw := (w.rows.physical j (w.actual.mem i)).1
  have ha := w.rows.member j
  have h := w.stable _ ha
  have hf := (w.rows.phase_cells w.stable w.failed w.cert w.phase
    (w.actual.mem i)).2.1.trig_signs_ne_zero
  rw [w.actual.source_eq w.stable w.failed w.cert i] at hf
  have ht := (axis_values_of_phase hw (value_phase h ha.1 _)).2
  have hp := div_pos (rootAmplitude_pos h (w.rows.frequency j)) hw
  have hh := Signed.pos_mul hp (Signed.of_decide hf.2.2.2 hf.2.1)
  rw [← ht] at hh
  change Signed _ ((oddAxis (w.rows.denominator (w.chart.rowIndex i))).eval (w.raw i)) at hh
  rwa [w.actual.corner w.stable w.failed w.cert, oddAxis_parityCorner] at hh

theorem weak_odd (d : Bool) (i : Fin w.chart.rows) :
    Signed (quadrantOddNegative (cell w.chart w.left w.right d i))
      ((od d (oddAxis w.poly)).eval (w.atNode d i)) :=
  od_signed d (oddAxis_degree_le (natDegree_numeratorPoly_le _)) (w.raw_cell_lt _)
    (w.raw_pos _) (w.raw_odd _)

theorem actual_odd (d : Bool) (i : Fin w.chart.rows) :
    Signed (quadrantOddNegative (source w.chart w.left w.right d i))
      ((H K d (quadrantOddNegative (cell w.chart w.left w.right d i))).eval (w.atNode d i)) := by
  rw [H,cell,turn_odd d (w.raw_cell_lt _)]
  exact od_signed d (end_degree K _).2 (w.raw_source_lt _) (w.raw_pos _) (w.raw_end _)

/-- A cell-two row in source cell three precedes the second lower odd root,
in both physical readings. -/
theorem later_odd (d : Bool) (i : Fin w.chart.rows)
    (hr : cell w.chart w.left w.right d i = 2)
    (hs : source w.chart w.left w.right d i = 3) :
    ∃ z > w.atNode d i, (H K d false).eval z = 0 := by
  have hroot (o : Bool) : (oddEnd K o).eval (bandPoint w.stable 3 o) = 0 :=
    bandEnd_root w.stable 3 o
  have hlt : bandPoint w.stable 3 true < bandPoint w.stable 3 false :=
    sourceRootEvents_strictMono w.stable w.failed
      (show rootIndex 3 true < rootIndex 3 false by decide)
  cases d
  · refine ⟨bandPoint w.stable 3 false, ?_, hroot false⟩
    change w.chart.cell w.left w.right i = 2 at hr
    change w.chart.source w.left w.right i = 3 at hs
    have h := (w.actual.band_order w.stable w.failed w.cert i 3).2.mpr hs.le
    rw [hr] at h
    exact lt_trans h hlt
  · refine ⟨(bandPoint w.stable 3 true)⁻¹, ?_, ?_⟩
    · change 7 - w.chart.cell w.left w.right i.rev = 2 at hr
      change 7 - w.chart.source w.left w.right i.rev = 3 at hs
      have h := (w.actual.band_order w.stable w.failed w.cert i.rev 3).1.mpr
        (show 3 < w.chart.source w.left w.right i.rev by omega)
      rw [show w.chart.cell w.left w.right i.rev = 5 by omega] at h
      exact (inv_lt_inv₀ (w.raw_pos i.rev) (bandPoint_pos w.stable 3 true)).mpr (hlt.trans h)
    · change (od true (oddEnd K true)).eval (coord true (bandPoint w.stable 3 true)) = 0
      rw [od_eval true (end_degree K true).2 (bandPoint_pos w.stable 3 true), hroot]
      simp

end
end SPR.N8.Witness
