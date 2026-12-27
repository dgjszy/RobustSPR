import SPR.N9.Words.Realization
import SPR.N9.Bands.Order

/-!
# Positions of marked rows relative to roots of their own corners

No comparison with a same-parity root of the unused endpoint is made
here. A contact need not be separated from that root.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound

noncomputable section

/-- Axis endpoint selected by a weak cell. -/
def choice (odd : Bool) (r : ℕ) : Bool :=
  if odd then quadrantOddNegative r else quadrantEvenNegative r

namespace Bands

/-- A one-based phase level in the eight-band order. -/
def level (odd : Bool) (i : Fin 4) : ℕ := 2 * i.val + 1 + odd.toNat

theorem phase_root {K : Box 9} (hs : K.Stable) (odd e o : Bool) (j : Fin 4) :
    rootPhase (corner K e o) (Real.sqrt (root hs odd (if odd then o else e) j)) =
      (level odd j : ℝ) * (Real.pi / 2) := by
  have ha := corner_mem K e o
  cases odd
  · change rootPhase (corner K e o) (Real.sqrt (root hs false e j)) = _
    rw [← roots_even hs e o]
    exact axisRoots_even_phase (by decide : 1 ≤ 9) ha.1 ha.2.1 (hs _ ha) j
  · change rootPhase (corner K e o) (Real.sqrt (root hs true o j)) = _
    rw [← roots_odd hs e o]
    exact axisRoots_odd_phase (by decide : 1 ≤ 9) ha.1 ha.2.1 (hs _ ha) j

end Bands

open Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Realization

variable (R : Realization K b d) {i j : Fin 10}

/-- Physical squared frequency in a live slot. -/
def t (i : Fin 10) : ℝ := (R.support.row i).frequency ^ 2

theorem inside (hi : d.chart.live i) : (R.support.row i).Inside :=
  (R.mode.live_iff i).mp hi

theorem pos (hi : d.chart.live i) : 0 < R.t i :=
  sq_pos_of_pos ((R.support.row i).physical_data (R.inside hi)).1

theorem order (hi : d.chart.live i) (hj : d.chart.live j) (h : i < j) : R.t i < R.t j :=
  sq_lt_of_compact_frequency_lt (by
    rw [((R.support.row i).physical_data (R.inside hi)).2.1,
      ((R.support.row j).physical_data (R.inside hj)).2.1]
    exact R.support.ordered h)

theorem index (hi : d.chart.live i) : (R.support.row i).cell R.phase = d.cell i :=
  (padded_inner R.phase _ (R.inside hi)).symm.trans (R.slots i)

theorem selected (hi : d.chart.live i) :
    (R.support.row i).den =
      corner K (choice false (d.cell i)) (choice true (d.cell i)) := by
  rw [(R.support.row i).selected R.phase R.ref (R.inside hi),R.index hi]
  rfl

theorem source (hi : d.chart.live i) : (R.support.row i).sourceCell R.phase = d.source i := by
  rw [Row.sourceCell,Pattern.source,R.index hi]
  simp only [R.mode.up_iff i]

theorem source_phase (hi : d.chart.live i) :
    InPhaseCell (d.source i)
      (rootPhase (R.support.row i).den (Real.sqrt (R.t i))) := by
  rw [t,Real.sqrt_sq ((R.support.row i).physical_data (R.inside hi)).1.le,← R.source hi]
  exact (R.support.row i).in_source R.phase R.ref (R.inside hi)

theorem at_level (hi : d.chart.live i) (odd : Bool) (k : Fin 4) :
    rootPhase (R.support.row i).den
      (Real.sqrt (root R.ref.stable odd (choice odd (d.cell i)) k)) =
        (level odd k : ℝ) * (Real.pi / 2) := by
  rw [R.selected hi]
  cases odd <;> exact phase_root R.ref.stable _ _ _ _

theorem before (hi : d.chart.live i) (odd : Bool) (k : Fin 4)
    (hs : d.source i < level odd k) :
    R.t i < root R.ref.stable odd (choice odd (d.cell i)) k := by
  have hd : 0 < (R.support.row i).den.natDegree := by rw [(R.support.row i).mem.2.1]; decide
  have hm := rootPhase_strictMono (R.ref.stable _ (R.support.row i).mem) hd
  apply (Real.sqrt_lt_sqrt_iff (R.pos hi).le).mp
  apply hm.lt_iff_lt.mp
  rw [R.at_level hi]
  exact (R.source_phase hi).2.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_of_lt hs) Real.pi_div_two_pos.le)

theorem after (hi : d.chart.live i) (odd : Bool) (k : Fin 4)
    (hs : level odd k ≤ d.source i) :
    root R.ref.stable odd (choice odd (d.cell i)) k < R.t i := by
  have hd : 0 < (R.support.row i).den.natDegree := by rw [(R.support.row i).mem.2.1]; decide
  have hm := rootPhase_strictMono (R.ref.stable _ (R.support.row i).mem) hd
  apply (Real.sqrt_lt_sqrt_iff (root_pos _ _ _ _).le).mp
  apply hm.lt_iff_lt.mp
  rw [R.at_level hi]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) Real.pi_div_two_pos.le).trans_lt
    (R.source_phase hi).1

end Realization
end
end SPR.N9

