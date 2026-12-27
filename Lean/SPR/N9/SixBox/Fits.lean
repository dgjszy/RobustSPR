import SPR.N9.SixBox.Basics
import SPR.N9.SixBox.Tree

/-!
# Closed dyadic containment for the six real positions
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
structure Fits (P : Point) (b : Cell) : Prop where
  h : Hi b.h P.H
  d : Lo b.d P.D
  D : Hi b.D P.D
  l : Lo b.l P.B
  R : Hi b.R P.B
  t : Lo b.t P.T
  T : Hi b.T P.T
  a : Lo b.a P.b
  c : Hi b.c P.b
  x : Lo b.x P.x
  y : Hi b.y P.x
  cu : b.c ≤ unit

namespace Fits
variable {P : Point} {b : Cell}

theorem root (P : Point) : Fits P Cell.root :=
  ⟨Hi.one.to P.hp.le P.h1.le,vhalf.le.trans ((P.half.trans P.hb).trans P.bd).le,
    Hi.one.to P.dp.le P.d1.le,vhalf.le.trans (P.half.trans P.hb).le,
    Hi.one.to P.bp.le P.b1.le,Lo.zero P.tp.le,Hi.one.to P.tp.le P.t1.le,
    Lo.zero P.ap.le,Hi.one.to P.ap.le P.a1.le,Lo.zero P.xp.le,Hi.one.to P.xp.le P.x1.le,le_rfl⟩

variable (h : Fits P b)
include h

theorem order : Fits P b.order := by
  have hB := h.R.best (h.D.to P.bp.le P.bd.le)
  have hH := h.h.best (hB.to P.hp.le P.hb.le)
  exact ⟨hH,h.d.best (h.l.to P.bd.le),h.D,h.l,hB,h.t,
    h.T.best (hH.to P.tp.le P.th.le),h.a,h.c.best (h.y.to P.ap.le P.bx.le),
    h.x.best (h.a.to P.bx.le),h.y,(min_le_left _ _).trans h.cu⟩

theorem alive : b.empty = false := by
  have hh : half < b.h := vlt.mp (vhalf.trans_lt (P.half.trans_le h.h.le))
  simp only [Cell.empty,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨⟨hh.not_ge,not_lt.mpr (h.d.ok h.D)⟩,not_lt.mpr (h.l.ok h.R)⟩,
    not_lt.mpr (h.t.ok h.T)⟩,not_lt.mpr (h.a.ok h.c)⟩,not_lt.mpr (h.x.ok h.y)⟩

theorem branch : Fits P b.cut.1 ∨ Fits P b.cut.2 := by
  unfold Cell.cut
  dsimp only
  split
  · rcases le_total P.B (val ((b.l + b.R) / 2)) with e|e
    · exact .inl {h with R := ⟨P.bp.le,e⟩}
    exact .inr {h with l := e}
  split
  · rcases le_total P.T (val ((b.t + b.T) / 2)) with e|e
    · exact .inl {h with T := ⟨P.tp.le,e⟩}
    exact .inr {h with t := e}
  split
  · rcases le_total P.b (val ((b.a + b.c) / 2)) with e|e
    · have := h.a.ok h.c
      have := h.cu
      exact .inl {h with c := ⟨P.ap.le,e⟩, cu := by dsimp; omega}
    exact .inr {h with a := e}
  rcases le_total P.x (val ((b.x + b.y) / 2)) with e|e
  · exact .inl {h with y := ⟨P.xp.le,e⟩}
  exact .inr {h with x := e}
end Fits

end
end SPR.N9.SixBox
