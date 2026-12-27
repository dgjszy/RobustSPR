import SPR.N9.SingleEnclosure.Domain

/-!
# Enclosure invariants

The seven split coordinates use closed bounds. Only I needs an extra
upper restriction. Additional coordinates may be tightened at each
iteration without splitting.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale SingleCalc Dyadic

structure Box (c : Tile) (t : Layout) : Prop where
  p : val c.p ≤ t.p
  P : t.p ≤ val c.P
  e : val c.e ≤ t.η
  E : t.η ≤ val c.E
  u : val c.u ≤ t.o
  U : t.o ≤ val c.U
  s : val c.s ≤ t.σ
  S : t.σ ≤ val c.S
  x : val c.x ≤ t.X
  X : t.X ≤ val c.X
  i : val c.i ≤ t.I
  I : t.I ≤ val c.I
  m : val c.m ≤ t.M
  M : t.M ≤ val c.M
  Iu : val c.I ≤ 1

structure Fits (v : State) (t : Layout) : Prop extends Box v.toTile t where
  q : val v.q ≤ t.q
  Q : t.q ≤ val v.Q
  Qu : val v.Q ≤ 1 / 2
  h : val v.h ≤ t.H
  K : val v.K ≤ t.K
  z : val v.z ≤ t.Z
  extra : val v.extra ≤ t.D - t.X

variable {c : Tile} {t : Layout} {v : State}

theorem origin (h : Laws t) : Box start t := by
  constructor <;> simp only [start,unit,zero,WindowProof.twice,mul_one]
  · exact t.pp.le
  · exact t.p1.le
  · exact t.ep.le
  · exact t.ew.le
  · exact t.op.le
  · exact h.o2.le
  · exact t.sigp.le
  · exact h.σ1.le
  · exact t.Xp.le
  · exact t.X1.le
  · exact t.Ip.le
  · exact t.I1.le
  · exact t.Mp.le
  · exact t.M1.le
  · exact le_rfl

theorem half_unit : val (scale / 2) = 1 / 2 := by norm_num [val,scale]

theorem begin_at (h : Laws t) (f : Box c t) : Fits (initial c) t := by
  refine ⟨f,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [initial,zero,half_unit]
  · exact t.qp.le
  · exact h.half.le
  · exact le_rfl
  · exact t.Hp.le
  · exact t.Kp.le
  · exact t.Zp.le
  · exact sub_nonneg.mpr t.XD.le

end SPR.N9.SingleEnclosure
end
