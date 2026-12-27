import SPR.N9.Terminal.Distances

/-!
# Individual logarithmic derivative bounds at the last contact
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

def Fbill := C.Z C.ρ+C.Z C.π+C.Z C.γ+C.Z C.δ
def Hbill := C.Z 0+C.Z C.ξ+C.Z C.K+C.Z C.N
def Xbill := C.Z C.r+C.Z C.s+C.Z C.h+0
def Vbill := C.Z C.c+C.Z C.d+C.Z C.j

theorem Fcost : Cost C.topF C.Fbill := by
  rw [topF,C.jetF]
  exact ((((C.one_rate _ C.ρq).mul
    (C.one_rate _ (C.πb.trans C.bq))).mul (C.one_rate _ C.γq)).mul
      (C.one_rate _ C.δq)).scale (C.lead_pos _ _)

theorem Hcost : Cost C.topH C.Hbill := by
  rw [topH,C.jetH]
  have hx : Cost C.B.X (C.Z 0) := by
    simpa only [S,Span.shift,const_zero,sub_zero] using C.one_rate 0 C.posq
  exact (((hx.mul (C.one_rate _ (C.ξπ.trans (C.πb.trans C.bq)))).mul
    (C.one_rate _ C.Kq)).mul (C.one_rate _ (C.Nδ.trans C.δq))).scale (C.lead_pos _ _)

theorem Xcost : Cost (-C.evenW) C.Xbill := by
  rw [evenW,C.jetX,← mul_neg,← mul_neg]
  have hx : Cost (-C.S C.l) 0 := by
    exact ⟨(C.B.finalFactor C.ql).pos true,by rw [mul_zero]; exact (C.B.finalFactor C.ql).slope _⟩
  exact ((((C.one_rate _ C.rq).mul
    (C.one_rate _ (C.su.trans (C.ui.trans (C.iK.trans C.Kq))))).mul
    (C.one_rate _ (C.hn.trans (C.ny.trans C.yq)))).mul hx).scale C.hp

theorem Vcost : Cost C.oddW C.Vbill := by
  rw [oddW,C.jetV]
  exact (((C.one_rate _ (C.cπ.trans (C.πb.trans C.bq))).mul
    (C.one_rate _ (C.dx.trans C.xq))).mul (C.one_rate _ (C.jp.trans C.pq))).scale C.lop

theorem width_cost (e : Bool) : Cost (jet C.B (C.width e)) (4*C.Z 0) := by
  have ht := C.coeffs e
  have he := Cost.width (B := C.B) ht.coeff ht.degree C.posq (ht.pos _ C.posq)
  unfold Z
  rw [sub_zero]
  norm_num at he
  exact he

end Chart

end
end SPR.N9.Terminal
