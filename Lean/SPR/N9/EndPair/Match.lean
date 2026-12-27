import SPR.N9.EndPair.Bills

/-!
# Both fourth powers retained in the logarithmic derivative bound
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth Terminal

def totalCost := C.total+C.Z C.p+C.Z C.N+C.Z C.δ+C.tilt+C.Z C.W-C.Z C.γ-C.Z C.Y+C.Z 0

theorem both :
    C.Fbill+C.Hbill+(C.Xbill+4*C.Z 0) ≤ C.totalCost ∧
    C.Fbill+C.Hbill+(C.Vbill+4*C.Z 0) ≤ C.totalCost := by
  have he := C.floor_le
  unfold floor at he
  have h₁ := C.Zlt C.origin C.αq
  have h₂ := C.Zlt (C.origin.trans C.αa) C.aq
  have h₃ := C.Zlt C.ab C.bq
  have h₄ := C.Zlt C.ρgate C.gateq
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
  · linarith only [he,h₁,h₂,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,C.Zlt C.rb C.bq,
      C.Zlt C.hL C.Lq,C.right_lt C.lz C.ql,C.tilt_bound,inv_pos.mpr C.posq,
      show C.Z 0 = C.q⁻¹ by simp [Z]]
  · linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₁,C.Zlt C.us C.sq,
      C.Zlt C.cπ C.πq,C.Zlt C.dg C.gq,C.Zlt C.jp C.pq,
      C.tilt_bound]

theorem strict : C.Z C.p+C.Z C.δ < C.Z C.first+C.Z C.last :=
  add_lt_add (C.Zlt C.pFirst C.pFirstLast) (C.Zlt C.δLast C.lastQ)

theorem price : C.Z C.Y+C.Z C.γ+(C.W-C.q)⁻¹ < C.Z C.N + C.Z 0 := by
  have hb := C.Fcost.mul C.Hcost
  have h₁ := (hb.mul (C.Xcost.mul (C.raw_cost false))).raise C.both.1
  have h₂ := (hb.mul (C.Vcost.mul (C.raw_cost true))).raise C.both.2
  have h : Cost C.full C.totalCost := by
    rw [C.phase,mul_add]
    exact h₁.add h₂
  have he := h.compare C.exact_L

  have hw : C.Z C.W = -(C.W-C.q)⁻¹ := by rw [Z,← neg_sub C.W,inv_neg]
  unfold totalCost at he
  linarith only [he,C.strict,hw]

end Chart

end
end SPR.N9.EndPair
