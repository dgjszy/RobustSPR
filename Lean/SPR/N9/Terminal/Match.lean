import SPR.N9.Terminal.Bills

/-!
# The two allocations of the same fourteen upper prices
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

def totalCost := C.total+C.Z C.p+C.Z C.N+C.Z C.δ-C.Z C.γ-C.Z C.Y

theorem both :
    C.Fbill+C.Hbill+(C.Xbill+4*C.Z 0) ≤ C.totalCost ∧
    C.Fbill+C.Hbill+(C.Vbill+4*C.Z 0) ≤ C.totalCost := by
  have hq := C.ξπ.trans (C.πb.trans C.bq)
  have heq := C.gate.ex.trans hq
  have haq := C.gate.right.trans heq
  have hzq := C.gate.za.trans haq
  have h₀ := C.Zlt C.origin (C.ωα.trans (C.gate.left.trans hzq))
  have h₁ := C.Zlt C.ωα (C.gate.left.trans hzq)
  have h₂ := C.Zlt C.gate.left hzq
  have h₃ := C.Zlt C.gate.za haq
  have h₄ := C.Zlt ((le_max_right _ _).trans_lt C.gate.re) heq
  have h₁₃ : C.Z C.r + C.Z C.ρ ≤ C.Z C.a + C.Z C.e := by
    have h₀' := add_lt_add (C.Zlt C.gate.ra haq) (C.Zlt C.gate.re heq)
    change C.Z (min C.r C.ρ) + C.Z (max C.r C.ρ) < C.Z C.a + C.Z C.e at h₀'
    rcases le_total C.r C.ρ with hr|hr
    · rw [min_eq_left hr,max_eq_right hr] at h₀'
      exact h₀'.le
    · rw [min_eq_right hr,max_eq_left hr,add_comm (C.Z C.ρ)] at h₀'
      exact h₀'.le
  have h₅ := C.Zlt (C.ξπ.trans C.πb) C.bq
  have h₆ := C.Zlt C.below (C.above.trans C.Kq)
  have h₈ := C.Zlt (C.vd.trans C.dx) C.xq
  have h₁₀ := C.Zlt (C.γn.trans C.ny) C.yq
  have h₁₁ := C.Zlt (C.yj.trans C.jp) C.pq
  have h₁₂ := C.Zlt (C.gate.right.trans (C.gate.ex.trans (C.ξπ.trans
    (C.πb.trans (C.bu.trans (C.above.trans C.Kv))))))
      (C.vd.trans (C.dx.trans C.xq))
  have he := C.floor_le
  unfold floor at he
  unfold Fbill Hbill Xbill Vbill totalCost
  constructor
  · linarith only [he,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₈,h₁₀,h₁₁,h₁₂,
      h₁₃,C.Zlt (C.hn.trans C.ny) C.yq]
  · linarith only [he,h₀,h₁,h₂,h₃,h₄,h₅,C.Zlt C.bu (C.above.trans C.Kq),h₁₀,h₁₂,
      C.Zlt (C.cπ.trans C.πb) C.bq,C.Zlt C.dx C.xq,C.Zlt C.jp C.pq]

theorem strict : C.Z C.p+C.Z C.δ < C.Z C.first+C.Z C.last :=
  add_lt_add (C.Zlt C.pFirst C.pFirstLast) (C.Zlt C.δLast C.lastQ)

theorem price : C.Z C.Y + C.Z C.γ < C.Z C.N := by
  have hb := C.Fcost.mul C.Hcost
  have h₁ := (hb.mul (C.Xcost.mul (C.width_cost true))).raise C.both.1
  have h₂ := (hb.mul (C.Vcost.mul (C.width_cost false))).raise C.both.2
  have h : Cost C.full C.totalCost := by
    rw [C.phase,mul_add]
    exact h₁.add h₂
  have he := h.compare C.exact_L
  unfold totalCost at he
  linarith only [he,C.strict]

end Chart

end
end SPR.N9.Terminal
