import SPR.N9.EndPair.Distances

/-!
# Both unnormalized widths have degree at most four
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth Terminal

def Fbill := C.Z C.start+C.Z C.π+C.Z C.γ+C.Z C.δ
def Hbill := C.Z C.ξ+C.Z C.K+C.Z C.N+C.Z C.W
def Xbill := C.Z C.r+C.Z C.s+C.Z C.h+C.Z C.l
def Vbill := C.Z 0+(C.Z C.c+C.Z C.d+C.Z C.j+C.Z C.z)

theorem Fcost : Cost C.frontF C.Fbill := by
  unfold frontF newCore
  exact ((((C.one_rate _ (C.startv.trans C.vq)).mul (C.one_rate _ C.πq)).mul
    (C.one_rate _ C.γq)).mul (C.one_rate _ C.δq)).scale (mul_pos C.move.pos C.κp)

theorem Hcost : Cost (-C.backH) C.Hbill := by
  unfold backH oddCore
  rw [← mul_neg,← mul_neg]
  have hw : C.Z C.farPole ≤ C.Z C.W := by
    rcases C.move.wo.eq_or_lt with h|h
    · unfold farPole; rw [h]
    exact (C.right_lt h C.move.pw).le
  exact ((((C.one_rate _ C.ξq).mul (C.one_rate _ C.Kq)).mul
    (C.one_rate _ (C.Nδ.trans C.δq))).mul
      ((C.right_cost _ C.move.pw).raise hw)).scale C.θp

theorem Xcost : Cost (-C.evenW) C.Xbill := by
  rw [evenW,C.jetX,← mul_neg,← mul_neg]
  exact ((((C.one_rate _ C.rq).mul (C.one_rate _ C.sq)).mul
    (C.one_rate _ C.hq)).mul (C.right_cost _ C.ql)).scale C.hip

theorem Vcost : Cost (-C.oddW) C.Vbill := by
  rw [oddW,C.jetV,← mul_neg,← mul_neg,← mul_neg]
  have hx : Cost C.span.X (C.Z 0) := by
    simpa only [S,Span.shift,const_zero,sub_zero] using C.one_rate 0 C.posq
  exact hx.mul (((((C.one_rate _ C.cq).mul (C.one_rate _ C.dq)).mul
    (C.one_rate _ C.jq)).mul (C.right_cost _ (C.ql.trans C.lz))).scale C.lop)
theorem raw_pos (e : Bool) : 0 < (C.A.W e).eval C.q := by
  have hp := C.tp 1 (by decide)
  have hd : (C.M.D.W (!e)).natDegree ≤ 4 :=
    (natDegree_sub_le ..).trans (max_le (C.M.edge _ _) (C.M.edge _ _))
  rw [q,x,A,Data.flip_width,reflected hd hp]
  apply mul_pos (pow_pos (inv_pos.mpr hp) _)
  rw [Data.W,eval_sub]
  exact sub_pos.mpr (C.gap _ hp.le)

theorem raw_cost (e : Bool) : Cost (jet C.span (C.A.W e)) (4*C.Z 0) := by
  have hd : (C.A.W e).natDegree ≤ 4 :=
    (natDegree_sub_le ..).trans (max_le (C.edge _ _) (C.edge _ _))
  have he := Cost.width (B := C.span) (C.widths e) hd C.posq (C.raw_pos e)
  unfold Z
  rw [sub_zero]
  norm_num at he
  exact he

end Chart

end
end SPR.N9.EndPair
