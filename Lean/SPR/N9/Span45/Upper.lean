import SPR.N9.Span45.Money

/-!
# Pay both nonzero endpoint prices before bounding the last spacing
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

theorem capital_ceiling :
    L.capital*(1+L.right L.d) < (1+L.right L.k)*(1+L.right L.p) := by
  have h : L.gain L.p + Real.log L.capital ≤ L.gain L.d + L.gain L.z - L.gain L.k := by
    by_contra! ha
    have hs := L.budget (t := L.gain L.p - (L.gain L.d + L.gain L.z - L.gain L.k))
      (by linarith only [ha,L.capital_log])
    linarith only [hs]
  have hz : L.gain L.z < 0 := step_neg L.uv L.vz
  rw [L.rstep L.vd,L.rstep L.vk,L.rstep L.vp] at h
  have ha := add_pos one_pos (L.rplus L.vd)
  have hb := add_pos one_pos (L.rplus L.vk)
  have hc := add_pos one_pos (L.rplus L.vp)
  apply (Real.log_lt_log_iff (mul_pos L.money ha) (mul_pos hb hc)).mp
  rw [Real.log_mul L.money.ne' ha.ne',Real.log_mul hb.ne' hc.ne']
  linarith only [h,hz]

theorem chord_F₁ : growth L.u L.v L.F₁ =
    L.gain L.ρ + L.gain L.π + L.gain L.γ + L.gain L.δ := by
  rw [factor_growth (L.ok.z_order false true).injective (L.ok.edge false true)
    (L.ok.root false true) L.F₁_pos.ne' L.blue.ne', Fin.sum_univ_four]

theorem chord_P : growth L.u L.v L.P =
    L.gain L.r + L.gain L.s + L.gain L.h + L.gain L.l := by
  rw [L.early.weak_growth L.early₂ L.ok false]
  rfl

end
end SPR.N9.Across45.Layout
