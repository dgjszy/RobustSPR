import SPR.N8.Orientation.Bands

/-!
# Seven oriented weak root events

In charts with both weak end coefficients present, all seven crossings
are at finite positive coordinates. This module compares each crossing
both with a row and with its two neighbouring source bands. The latter
comparisons are closed so that no generic-position assumption is needed.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K)

/-- No loss in the constant and leading coefficients of the weak polynomial. -/
structure Regular : Prop where
  low : W.chart.offset = 0
  high : W.chart.dropTop = 0

namespace Regular

variable {W} (R : W.Regular)

include R

theorem origin : W.phase.origin = false := by
  have hh := R.low
  by_contra! h
  have he := W.phase.hasOrigin.mp (by simpa using h)
  rw [W.actual.left,if_pos he] at hh
  contradiction

theorem count : W.phase.rootCount = 7 := by
  have h := W.phase.core_degree
  rw [R.origin] at h
  have hd := W.degree
  rw [R.high] at hd
  simp only [Bool.false_eq_true,↓reduceIte,add_zero] at h hd
  unfold ReferencePhase.rootCount
  rw [h,show (numeratorPoly W.cert.weak).natDegree = 8 from hd]

/-- Index in the Hurwitz-core root list. -/
def event (i : Fin 7) := Fin.cast R.count.symm i

theorem level (i : Fin 7) : W.phase.rootLevel (R.event i) = i.val + 1 := by
  simp [ReferencePhase.rootLevel,event,R.origin]

/-- Physical weak roots in the original order. -/
def rawRoot (i : Fin 7) := W.phase.rootEvent (R.event i)

theorem pos (i : Fin 7) : 0 < R.rawRoot i := W.phase.rootEvent_pos _

theorem mono : StrictMono R.rawRoot :=
  fun _ _ hij ↦ W.phase.rootEvent_strictMono (show R.event _ < R.event _ from hij)

/-- Weak roots in the current orientation. -/
def root (d : Bool) (i : Fin 7) := coord d (R.rawRoot (idx d i))

theorem root_pos (d : Bool) (i : Fin 7) : 0 < R.root d i :=
  coord_pos d (R.pos _)

theorem root_mono (d : Bool) : StrictMono (R.root d) :=
  oriented_strict _ R.pos R.mono d

theorem root_even (d : Bool) (i : Fin 7) (hi : i.val % 2 = 0) :
    (ev d (evenAxis W.poly)).eval (R.root d i) = 0 := by
  have hh : W.phase.rootLevel (R.event (idx d i)) % 2 = 1 := by
    rw [R.level]
    cases d <;> simp only [idx,↓reduceIte,Bool.false_eq_true,Fin.val_rev] <;> omega
  have he : (evenAxis W.poly).eval (R.rawRoot (idx d i)) = 0 := W.phase.even_axis_root _ hh
  cases d
  · exact he
  · have hd : (evenAxis W.poly).natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
    simp only [root,ev,coord,↓reduceIte,reflected hd (R.pos _),he,mul_zero]

theorem root_odd (d : Bool) (i : Fin 7) (hi : i.val % 2 = 1) :
    (od d (oddAxis W.poly)).eval (R.root d i) = 0 := by
  have hh : W.phase.rootLevel (R.event (idx d i)) % 2 = 0 := by
    rw [R.level]
    cases d <;> simp only [idx,↓reduceIte,Bool.false_eq_true,Fin.val_rev] <;> omega
  have he : (oddAxis W.poly).eval (R.rawRoot (idx d i)) = 0 := W.phase.odd_axis_root _ hh
  rw [root,od_eval d (oddAxis_degree_le (natDegree_numeratorPoly_le _)) (R.pos _),he]
  simp

theorem raw_compare (i : Fin W.chart.rows) (j : Fin 7) :
    (R.rawRoot j < W.raw i ↔ j.val < W.chart.cell W.left W.right i) ∧
    (W.raw i < R.rawRoot j ↔ W.chart.cell W.left W.right i ≤ j.val) := by
  have hw := (W.rows.physical _ (W.actual.mem i)).1
  have hc := (W.rows.phase_cells W.stable W.failed W.cert W.phase (W.actual.mem i)).1
  have hx := W.phase.rootEvent_compare (R.event j) hw hc
  rw [W.actual.cells,R.level] at hx
  exact ⟨hx.1,hx.2.trans (by omega)⟩

theorem compare (d : Bool) (i : Fin W.chart.rows) (j : Fin 7) :
    (R.root d j < W.atNode d i ↔ j.val < cell W.chart W.left W.right d i) ∧
    (W.atNode d i < R.root d j ↔ cell W.chart W.left W.right d i ≤ j.val) := by
  cases d
  · exact R.raw_compare i j
  · have hs := W.raw_cell_lt i.rev
    have h := R.raw_compare i.rev j.rev
    simp only [root,atNode,idx,cell,turn,coord,↓reduceIte]
    rw [inv_lt_inv₀ (R.pos _) (W.raw_pos _),inv_lt_inv₀ (W.raw_pos _) (R.pos _),h.1,h.2]
    simp only [Fin.val_rev]
    omega

end Regular
end
end SPR.N8.Witness
