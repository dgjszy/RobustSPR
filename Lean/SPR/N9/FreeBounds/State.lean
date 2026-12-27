import SPR.N9.FreeLine.Tilt
import SPR.N9.FreeCalc.Tile
import SPR.N9.SingleEnclosure.Rules

/-!
# The closed domain and the substages of one necessary-condition test
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

/-- Initial intervals are closed, including every eventual split face. -/
structure Box (c : Tile) (t : FreeUnit.Chart) : Prop where
  q : val c.q ≤ t.Q
  Q : t.Q ≤ val c.Q
  t0 : val c.t ≤ t.T
  T : t.T ≤ val c.T
  m : val c.m ≤ t.m
  M : t.m ≤ val c.M
  s : val c.s ≤ t.S
  S : t.S ≤ val c.S
  d : val c.d ≤ t.D
  D : t.D ≤ val c.D
  x : val c.x ≤ t.ξ
  X : t.ξ ≤ val c.X
  b : val c.b ≤ t.b
  B : t.b ≤ val c.B
  Tu : val c.T ≤ 1
  Mu : val c.M ≤ 1
  Su : val c.S ≤ 1
  Du : val c.D ≤ 1
  Xu : val c.X ≤ 1
  Bu : val c.B ≤ 1

/-- A point persists in every accepted tightening of the state. -/
structure Fits (v : State) (t : FreeUnit.Chart) : Prop extends Box v.toTile t where
  a : val v.a < t.a
  A : t.a < val v.A
  Au : val v.A ≤ 3 / 4
  u : t.u ≤ val v.u
  uu : val v.u ≤ 1
  et : t.η + t.u ≤ val v.et
  need : val v.need < t.μ
  mass : t.μ ≤ val v.mass
  delta : val v.delta ≤ t.Δ
  total : val v.total ≤ t.total
  rl : val v.rl < t.r
  rh : t.r ≤ val v.rh
  rhu : val v.rh ≤ 1

theorem three_eq : val three = 3 / 4 := by norm_num [three,val,scale]
theorem q_top : val (15 * scale / 2) = 15 / 2 := by norm_num [val,scale]

theorem origin (t : FreeUnit.Chart) : Box start t := by
  have hx := t.ξπ.trans (t.πi.trans t.io)
  have hb : t.b < 1 := by linarith only [t.mb,t.Co,t.mp]
  constructor <;> simp only [start,unit,zero,q_top]
  · exact t.Qp.le
  · linarith only [t.tail]
  · exact t.tp.le
  · exact t.to_one.le
  · exact t.mp.le
  · exact t.mo.le
  · exact t.sp.le
  · exact t.so.le
  · exact t.Dp.le
  · exact t.Do.le
  · exact t.ξp.le
  · exact hx.le
  · exact t.bp.le
  · exact hb.le
  all_goals exact le_rfl

theorem begin_at {t : FreeUnit.Chart} {c : Tile} (h : Box c t) : Fits (initial c) t := by
  have ht := t.ηξ.trans (t.ξπ.trans (t.πi.trans t.io))
  refine ⟨h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [initial,zero,unit,three_eq,twice]
  · exact t.ap
  · linarith only [t.head,t.w_limit]
  · exact le_rfl
  · exact t.uo.le
  · exact le_rfl
  · linarith only [t.uo,ht]
  · exact t.μp
  · exact t.μo.le
  · exact t.Δp.le
  · exact t.total_pos.le
  · exact t.rp
  · exact t.ro.le
  · exact le_rfl


end SPR.N9.FreeBounds
end
