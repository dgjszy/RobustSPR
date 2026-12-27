import SPR.N9.Pane.Tree
import SPR.N9.Pole44.Funds
import SPR.N8.Dyadic.Interval

/-!
# One real point and its directed bounds
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

/-- All bounds refer to the same Geometry and to one and the same σ.
Only the upper endpoints need separate range invariants. -/
structure Fits (G : Geometry) (σ : ℝ) (r : Cell) : Prop extends Tests G σ where
  i : Lo r.i G.i
  I : Hi r.I G.i
  b : Lo r.b G.b
  B : Hi r.B G.b
  j : Lo r.j G.J
  J : Hi r.J G.J
  d : Lo r.d G.δ
  D : Hi r.D G.δ
  h : Lo r.h G.H
  H : Hi r.H G.H
  z : Lo r.z G.z
  Z : Hi r.Z G.z
  w : Hi r.w G.w
  P : Hi r.P (G.P σ)
  limI : r.I ≤ unit
  limB : r.B ≤ unit
  limJ : r.J ≤ unit
  limD : r.D ≤ unit
  limH : r.H ≤ unit
  limW : r.w < unit

namespace Fits

variable {G : Geometry} {σ : ℝ}

theorem initial (A : Tests G σ) : Fits G σ Cell.initial := by
  have hu : G.H < 1 := by linarith only [A.muH,A.μp]
  have hz : G.z < 1/2 := by linarith only [G.zb,G.bi,G.ia]
  have hp := G.kp.trans A.kP
  refine ⟨A,Lo.zero G.ip.le,Hi.one.to G.ip.le G.i1.le,Lo.zero G.bp.le,Hi.one.to G.bp.le G.b1.le,
    Lo.zero G.Jpos.le,Hi.one.to G.Jpos.le G.J1.le,Lo.zero G.δp.le,Hi.one.to G.δp.le G.δ1.le,
    Lo.zero G.Hp.le,Hi.one.to G.Hp.le hu.le,Lo.zero G.zp.le,
    ⟨G.zp.le,hz.le.trans_eq vhalf.symm⟩,⟨G.wp.le,A.small.le.trans ?_⟩,
    ⟨hp.le,A.Pbound.trans ?_⟩,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,by decide⟩
  · norm_num [Cell.initial,val,unit]
  · change 1 + G.v ≤ val (2*unit)
    rw [vmul,vone]
    norm_num
    linarith only [G.vk,G.kl]

variable {r : Cell} (h : Fits G σ r)
include h

theorem live : r.empty = false := by
  simp only [Cell.empty,Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne,not_lt]
  exact ⟨⟨⟨⟨⟨⟨⟨h.i.ok h.I,h.b.ok h.B⟩,h.j.ok h.J⟩,h.d.ok h.D⟩,h.h.ok h.H⟩,
    h.z.ok h.Z⟩,(h.w.pos G.wp).ne'⟩,(h.P.pos (G.kp.trans h.kP)).ne'⟩

end Fits
end
end SPR.N9.Pane
