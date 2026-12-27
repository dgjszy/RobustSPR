import SPR.N9.LongPair.Distances

/-!
# Upper rates retaining the remote pole in both summands
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open Terminal

def Fbill := C.Z C.start+C.Z C.π+C.Z C.γ+C.Z C.δ
def Hbill := C.Z C.ξ+C.Z C.K+C.Z C.N+C.Z C.W
def Xbill := C.Z C.r+C.Z C.s+C.Z C.h+C.Z C.l
def Vbill := C.Z 0+(C.Z C.c+C.Z C.d+C.Z C.j+C.Z C.z)

theorem Fcost : Cost C.frontF C.Fbill := by
  unfold frontF newCore
  exact ((((C.one_rate _ (C.startv.trans C.vq)).mul (C.one_rate _ C.πq)).mul
    (C.one_rate _ C.γq)).mul (C.one_rate _ C.δq)).scale (mul_pos C.move.pos (C.focus_pos false))

theorem Hcost : Cost (-C.backH) C.Hbill := by
  unfold backH oddCore
  rw [← mul_neg,← mul_neg]
  have hw : C.Z C.farPole ≤ C.Z C.W := by
    rcases C.move.wo.eq_or_lt with h|h
    · unfold farPole; rw [h]
    exact (C.right_lt h C.move.pw).le
  exact ((((C.one_rate _ C.ξq).mul (C.one_rate _ C.Kq)).mul
    (C.one_rate _ (C.Nδ.trans C.δq))).mul
      ((C.right_cost _ C.move.pw).raise hw)).scale (C.lead_pos _ _)

theorem Xcost : Cost (-C.evenW) C.Xbill := by
  rw [evenW,C.jetX,← mul_neg,← mul_neg]
  exact ((((C.one_rate _ C.rq).mul (C.one_rate _ C.sq)).mul
    (C.one_rate _ C.hq)).mul (C.right_cost _ C.ql)).scale C.hp

theorem Vcost : Cost (-C.oddW) C.Vbill := by
  rw [oddW,C.jetV,← mul_neg,← mul_neg,← mul_neg]
  have hx : Cost C.span.X (C.Z 0) := by
    simpa only [S,Span.shift,const_zero,sub_zero] using C.one_rate 0 C.posq
  exact hx.mul (((((C.one_rate _ C.cq).mul (C.one_rate _ C.dq)).mul
    (C.one_rate _ C.jq)).mul (C.right_cost _ (C.ql.trans C.lz))).scale C.lop)

theorem even_cost : Cost C.E (4*C.Z 0) := by
  have ht := C.coeffs false
  have he := Cost.width (B := C.span) ht.coeff ht.degree C.posq (ht.pos _ C.posq)
  unfold Z
  rw [sub_zero]
  norm_num at he
  exact he

theorem odd_cost : Cost C.D₀ (3*C.Z 0) := by
  have ht := C.coeffs true
  have hd : (C.width true).natDegree ≤ 3 := C.width_bound true
  have he := Cost.width (B := C.span) ht.coeff hd C.posq (ht.pos _ C.posq)
  unfold Z
  rw [sub_zero]
  norm_num at he
  exact he

end Chart

end
end SPR.N9.LongPair
