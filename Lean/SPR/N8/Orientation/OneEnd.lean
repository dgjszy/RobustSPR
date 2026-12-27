import SPR.N8.Orientation.Bands
import SPR.N8.Middle.Tangency

/-!
# Reading a weak endpoint as the origin

The original zero-end and infinity-end cases have the same oriented
six positive weak crossings. The missing crossing is retained as the
root at the physical origin, and the opposite end has strictly positive
coefficient. All four even roots are therefore available for factoring.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K)

/-- The unique omitted endpoint lies at the oriented origin. -/
structure OneEnd (d : Bool) : Prop where
  low : startLoss W.chart d = 1
  high : finishLoss W.chart d = 0

namespace OneEnd

variable {W} {d : Bool} (R : W.OneEnd d)

include R

theorem origin : W.phase.origin = !d := by
  have h : W.chart.offset = if d then 0 else 1 := by
    cases d
    · exact R.low
    · exact R.high
  rw [W.actual.left] at h
  have hh := W.phase.hasOrigin
  cases d <;> split_ifs at h <;> simp_all

theorem count : W.phase.rootCount = 6 := by
  have h := W.phase.core_degree
  rw [R.origin] at h
  have hd := W.degree
  have hh : W.chart.dropTop = if d then 1 else 0 := by
    cases d
    · exact R.high
    · exact R.low
  rw [hh] at hd
  unfold ReferencePhase.rootCount
  change W.phase.core.natDegree + _ = W.poly.natDegree at h
  cases d <;> simp at h hd <;> omega

/-- Core index before reversal. -/
def event (i : Fin 6) := Fin.cast R.count.symm i

/-- Weak root on the original positive axis. -/
def rawRoot (i : Fin 6) := W.phase.rootEvent (R.event i)

/-- Six weak roots in increasing oriented order. -/
def root (i : Fin 6) := coord d (R.rawRoot (idx d i))

theorem pos (i : Fin 6) : 0 < R.rawRoot i := W.phase.rootEvent_pos _

theorem root_pos (i : Fin 6) : 0 < R.root i := coord_pos d (R.pos _)

theorem mono : StrictMono R.root :=
  oriented_strict _ R.pos
    (fun _ _ h ↦ W.phase.rootEvent_strictMono (show R.event _ < R.event _ from h)) d

theorem level (i : Fin 6) :
    W.phase.rootLevel (R.event (idx d i)) = if d then 6 - i.val else i.val + 2 := by
  rw [ReferencePhase.rootLevel,R.origin]
  cases d <;> simp [event,idx,Fin.val_rev]; omega

theorem root_even (i : Fin 6) (hi : i.val % 2 = 1) :
    (ev d (evenAxis W.poly)).eval (R.root i) = 0 := by
  have hh : W.phase.rootLevel (R.event (idx d i)) % 2 = 1 := by
    rw [R.level]
    split <;> omega
  have he : (evenAxis W.poly).eval (R.rawRoot (idx d i)) = 0 := W.phase.even_axis_root _ hh
  cases d
  · exact he
  · have hd : (evenAxis W.poly).natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
    simp only [root,ev,coord,↓reduceIte,reflected hd (R.pos _),he,mul_zero]

theorem compare (i : Fin W.chart.rows) (j : Fin 6) :
    (R.root j < W.atNode d i ↔ j.val + 2 ≤ cell W.chart W.left W.right d i) ∧
    (W.atNode d i < R.root j ↔ cell W.chart W.left W.right d i < j.val + 2) := by
  have hw := (W.rows.physical _ (W.actual.mem (idx d i))).1
  have hc := (W.rows.phase_cells W.stable W.failed W.cert W.phase (W.actual.mem (idx d i))).1
  have hx := W.phase.rootEvent_compare (R.event (idx d j)) hw hc
  rw [W.actual.cells,R.level] at hx
  change (R.rawRoot (idx d j) < W.raw (idx d i) ↔ _) ∧
    (W.raw (idx d i) < R.rawRoot (idx d j) ↔ _) at hx
  cases d
  · exact hx
  · have hs := W.raw_cell_lt i.rev
    simp only [root,atNode,idx,cell,turn,coord,↓reduceIte] at hx ⊢
    rw [inv_lt_inv₀ (R.pos _) (W.raw_pos _),inv_lt_inv₀ (W.raw_pos _) (R.pos _),hx.1,hx.2]
    omega

theorem zero : (ev d (evenAxis W.poly)).eval 0 = 0 := by
  have hh := R.low
  cases d
  · change W.chart.offset = 1 at hh
    rw [W.actual.left] at hh
    split at hh
    · rename_i h
      simp [ev,← coeff_zero_eq_eval_zero,coeff_evenAxis,poly,h]
    · contradiction
  · change W.chart.dropTop = 1 at hh
    rw [W.actual.right] at hh
    split at hh
    · rename_i h
      simp [ev,← coeff_zero_eq_eval_zero,coeff_reflect,coeff_evenAxis,poly,h]
    · contradiction

theorem four : Middle.Four (ev d (evenAxis W.poly)) 0 (R.root 1) (R.root 3) (R.root 5) :=
  ⟨ev_degree _ (evenAxis_degree_le (natDegree_numeratorPoly_le _)),
    R.root_pos _,R.mono (by decide),R.mono (by decide),R.zero,
    R.root_even _ rfl,R.root_even _ rfl,R.root_even _ rfl⟩

theorem leading : 0 < (ev d (evenAxis W.poly)).leadingCoeff := by
  have he : startLoss W.chart (!d) = 0 := by cases d <;> exact R.high
  have hp := W.positive_at_start (!d) he
  have ht : 0 < (ev d (evenAxis W.poly)).coeff 4 := by
    cases d <;> simpa [ev,← coeff_zero_eq_eval_zero,coeff_reflect,
      show revAt 4 4 = 0 by rfl] using hp
  have hd := R.four.degree.antisymm (le_natDegree_of_ne_zero ht.ne')
  rw [leadingCoeff,hd]
  exact ht

end OneEnd
end
end SPR.N8.Witness
