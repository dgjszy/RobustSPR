import SPR.N9.Span45.Room

/-!
# Retain the two late costs and the actual endpoint prices
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

def fee := L.capital *
  ((1+L.right L.γ)/(1+L.right L.m)) * ((1+L.right L.j)/(1+L.right L.m))

theorem fee_gt : L.capital < L.fee := by
  have hm := add_pos one_pos (L.rplus L.vm)
  have h₁ := (one_lt_div hm).mpr (add_lt_add_right (L.rmono L.vγ (L.γj.trans L.jm)) 1)
  have h₂ := (one_lt_div hm).mpr (add_lt_add_right (L.rmono L.vj L.jm) 1)
  unfold fee
  rw [mul_assoc]
  exact lt_mul_of_one_lt_right L.money (one_lt_mul_of_lt_of_le h₁ h₂.le)

theorem fee_pos : 0 < L.fee := L.money.trans L.fee_gt

theorem fee_log :
    Real.log L.fee = growth L.u L.v L.F₁ - growth L.u L.v L.E +
      (L.gain L.m - L.gain L.γ) + (L.gain L.m - L.gain L.j) := by
  have hm := add_pos one_pos (L.rplus L.vm)
  have hg := add_pos one_pos (L.rplus L.vγ)
  have hj := add_pos one_pos (L.rplus L.vj)
  rw [fee,Real.log_mul (mul_pos L.money (div_pos hg hm)).ne' (div_pos hj hm).ne',
    Real.log_mul L.money.ne' (div_pos hg hm).ne',Real.log_div hg.ne' hm.ne',
    Real.log_div hj.ne' hm.ne',L.capital_log,L.rstep L.vm,L.rstep L.vγ,L.rstep L.vj]
  ring

theorem fee_budget :
    Real.log L.fee + L.gain L.p + L.gain L.i - L.gain L.β <
      L.gain L.d + L.gain L.z - L.gain L.k := by
  have h := L.early.balance L.early₂ L.ok false true (by decide) (by decide)
  rw [L.early.edge_growth L.early₂ L.ok false false (by decide),
    L.early.edge_growth L.early₂ L.ok true true (by decide),
    L.early.weak_growth L.early₂ L.ok true] at h
  change growth L.u L.v L.P + (L.gain L.f+L.gain L.i+L.gain L.k+L.gain L.n) =
    L.gain 0+(L.gain L.c+L.gain L.d+L.gain L.j+L.gain L.z)+
      (L.gain L.ξ+L.gain L.β+L.gain L.N+L.gain L.O) at h
  have hw := L.chord_F₁
  have hs := L.saturated
  rw [L.fee_log]
  unfold gain at h hw hs ⊢
  linarith only [h,hs,hw,step_left L.uv L.fpos L.fu,step_left L.uv L.ρc L.cu,
    step_left L.uv L.ca L.au,step_left L.uv L.ξπ L.πu,step_left L.uv L.πb L.bu,
    step_right L.uv L.vδ L.δn,step_right L.uv L.vN (L.Nδ.trans L.δp),step_neg L.uv L.vO]

end
end SPR.N9.Across45.Layout
