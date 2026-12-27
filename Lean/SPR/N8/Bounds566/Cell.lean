import SPR.N8.Bounds566.State
import SPR.N8.Dyadic.Scalar
import SPR.N8.Projection566.Far

/-!
# Closed bounds for the seven coordinates and auxiliary prices
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

/-- The seven coordinates and all derived bounds have to hold
simultaneously for the same actual contact configuration. -/
structure Fits (A : Profile) (b : Cell) : Prop where
  p : Lo b.p A.p
  P : Hi b.P A.p
  e : Lo b.e A.e
  E : Hi b.E A.e
  u : Lo b.u A.u
  U : Hi b.U A.u
  s : Lo b.s A.σ
  S : Hi b.S A.σ
  x : Lo b.x A.X
  X : Hi b.X A.X
  i : Lo b.i A.I
  I : Hi b.I A.I
  m : Lo b.m A.M
  M : Hi b.M A.M
  q : Lo b.q A.q
  Q : Hi b.Q A.q
  c : Lo b.c A.c
  C : Hi b.C A.c
  z : Lo b.z A.Z
  h : Lo b.h A.H
  k : Lo b.k A.K
  n : Lo b.n A.N
  N : Hi b.N A.N
  L : Hi b.L A.κ
  d : Lo b.d A.D
  D : Hi b.D A.D
  T : Hi b.T A.V

theorem start (A : Profile) : Fits A initial where
  p := Lo.zero A.pp.le
  P := Hi.one.to A.pp.le A.p1.le
  e := Lo.zero A.ep.le
  E := Hi.one.to A.ep.le A.e1.le
  u := Lo.zero A.up.le
  U := Hi.one.to A.up.le A.u1.le
  s := Lo.zero A.σp.le
  S := Hi.one.to A.σp.le A.σ1.le
  x := Lo.zero A.Xp.le
  X := Hi.one.to A.Xp.le A.X1.le
  i := Lo.zero A.Ip.le
  I := Hi.one.to A.Ip.le A.I1.le
  m := Lo.zero A.Mp.le
  M := Hi.one.to A.Mp.le A.M1.le
  q := Lo.zero A.qp.le
  Q := ⟨A.qp.le, by change A.q ≤ val half; rw [vhalf]; linarith only [A.half]⟩
  c := Lo.zero A.cp.le
  C := Hi.one.to A.cp.le A.c1.le
  z := Lo.zero A.Zp.le
  h := Lo.zero A.Hp.le
  k := Lo.zero A.Kp.le
  n := Lo.zero A.Np.le
  N := Hi.one.to A.Np.le A.N1.le
  L := Hi.one.to A.κp.le A.κ1.le
  d := Lo.zero A.Dp.le
  D := Hi.one.to A.Dp.le (A.DV.trans A.V1).le
  T := Hi.one.to A.Vp.le A.V1.le

variable {A : Profile} {b : Cell}

theorem Fits.alive (h : Fits A b) : b.dead = false := by
  simp only [Cell.dead, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    not_lt, not_le, gt_iff_lt, ge_iff_le]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.q.ok h.Q, h.z.lt_one A.Z1⟩, h.s.ok h.S⟩,
    h.m.ok h.M⟩, h.x.lt h.D A.XD⟩, h.i.ok h.I⟩, h.p.ok h.P⟩, h.e.ok h.E⟩,
    h.u.ok h.U⟩, h.c.ok h.C⟩, h.n.lt h.L A.Nκ⟩, h.k.lt h.M (A.KH.trans A.HM)⟩,
    h.d.lt h.T A.DV⟩, h.h.lt h.M A.HM⟩, h.x.ok h.X⟩

end
end SPR.N8.Bounds566
