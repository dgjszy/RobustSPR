import SPR.N9.LongPair.Bills

/-!
# Joint slope comparison with a strictly positive extra price
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open Terminal

def totalCost := C.total+C.Z C.p+C.Z C.N+C.Z C.δ+C.Z C.remote+C.Z C.W-C.Z C.γ-C.Z C.Y

theorem both :
    C.Fbill+C.Hbill+(C.Xbill+4*C.Z 0) ≤ C.totalCost ∧
    C.Fbill+C.Hbill+(C.Vbill+3*C.Z 0) ≤ C.totalCost := by
  have he := C.floor_le
  unfold floor at he
  have h₁ := C.Zlt C.origin C.αq
  have h₂ := C.Zlt C.gate.left C.aq
  have h₃ := C.Zlt (C.gate.za) C.bq
  have h₄ := C.Zlt C.gate.re (C.gate.ex.trans C.ξq)
  have h₅ := C.Zlt C.πu C.uq
  have h₆ := C.Zlt C.ξπ C.πq
  have h₇ := C.Zlt C.sv C.vq
  have h₈ := C.Zlt C.γL C.Lq
  have h₉ := C.Zlt C.Lw C.wq
  have h₁₀ := C.Zlt C.γp C.pq
  have h₁₁ := C.Zlt (C.αi.trans (C.iK.trans C.Kf)) C.fq
  have h₁₂ := C.Zlt (C.fd.trans C.dg) C.gq
  unfold Fbill Hbill Xbill Vbill totalCost
  constructor
  · linarith only [he,h₁,h₂,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,C.Zlt C.gate.ra C.bq,
      C.Zlt C.hL C.Lq,C.right_lt (C.lz.trans (C.ze.trans C.eremote)) C.ql]
  · linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₁,C.Zlt C.us C.sq,
      C.Zlt C.cπ C.πq,C.Zlt C.dg C.gq,C.Zlt C.jp C.pq,
      C.right_lt (C.ze.trans C.eremote) (C.ql.trans C.lz)]

theorem strict : C.Z C.p+C.Z C.δ < C.Z C.first+C.Z C.last :=
  add_lt_add (C.Zlt C.pFirst C.pFirstLast) (C.Zlt C.δLast C.lastQ)

theorem price : C.Z C.Y+C.Z C.γ+(C.W-C.q)⁻¹ < C.Z C.N := by
  have hb := C.Fcost.mul C.Hcost
  have h₁ := (hb.mul (C.Xcost.mul C.even_cost)).raise C.both.1
  have h₂ := (hb.mul (C.Vcost.mul C.odd_cost)).raise C.both.2
  have h : Cost C.full C.totalCost := by
    rw [C.phase,mul_add]
    exact h₁.add h₂
  have he := h.compare C.exact_L
  have hn : 0 < C.Z C.negRoot := inv_pos.mpr (sub_pos.mpr (C.neg_lt.trans C.posq))
  have hw : C.Z C.W = -(C.W-C.q)⁻¹ := by rw [Z,← neg_sub C.W,inv_neg]
  unfold totalCost at he
  linarith only [he,C.strict,hn,hw]

end Chart

end
end SPR.N9.LongPair
