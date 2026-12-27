import SPR.N9.Across45.Reach
import SPR.N9.Normal.Chords

/-!
# Keep the two inner true roots in the logarithmic comparison
-/

namespace SPR.N9.Across45

noncomputable section

open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)

open Relay

theorem budget_inner :
    L.gain L.p + L.gain L.i - L.gain L.β < L.gain L.d + L.gain L.z - L.gain L.k := by
  have h₀ := L.early.balance L.early₂ L.ok false true (by decide) (by decide)
  rw [L.early.edge_growth L.early₂ L.ok false false (by decide),
    L.early.edge_growth L.early₂ L.ok true true (by decide),
    L.early.weak_growth L.early₂ L.ok true] at h₀
  change growth L.u L.v L.P + (L.gain L.f+L.gain L.i+L.gain L.k+L.gain L.n) =
    L.gain 0+(L.gain L.c+L.gain L.d+L.gain L.j+L.gain L.z)+
      (L.gain L.ξ+L.gain L.β+L.gain L.N+L.gain L.O) at h₀
  have hw : growth L.u L.v L.F₁ = L.gain L.ρ + L.gain L.π + L.gain L.γ + L.gain L.δ := by
    rw [factor_growth (L.ok.z_order false true).injective (L.ok.edge false true)
      (L.ok.root false true) L.F₁_pos.ne' ((L.ok.pos false _ L.vpos).trans L.second).ne',
      Fin.sum_univ_four]
  unfold gain at h₀ hw ⊢
  have hs := L.saturated
  unfold gain at hs
  linarith only [L.first_bound,h₀,hs,hw,step_left L.uv L.fpos L.fu,step_left L.uv L.ρc L.cu,
    step_left L.uv L.ca L.au,step_left L.uv L.ξπ L.πu,step_left L.uv L.πb L.bu,
    step_right L.uv L.vj L.jm,
    step_right L.uv L.vγ L.γj,step_right L.uv L.vδ L.δn,
    step_right L.uv L.vN (L.Nδ.trans L.δp),step_neg L.uv L.vO]

end Layout

end
end SPR.N9.Across45
