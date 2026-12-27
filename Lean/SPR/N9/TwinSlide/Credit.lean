import SPR.N9.TwinSlide.Layout
import SPR.N9.Coupled.Balance

/-!
# Leave a strict reserve after passage to the limit
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45 Ratio
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- The first upper mark can borrow the remote odd pole. -/
theorem reserve_extra (L : Layout) :
    L.gain L.a - L.gain L.ρ + (L.gain L.p - L.gain L.N) < L.gain L.O - L.gain L.p := by
  have h := L.early.balance L.early₂ L.ok false true (by decide) (by decide)
  rw [L.early.edge_growth L.early₂ L.ok false false (by decide),
    L.early.edge_growth L.early₂ L.ok true true (by decide),
    L.early.weak_growth L.early₂ L.ok true] at h
  change growth L.u L.v L.P + (L.gain L.f+L.gain L.i+L.gain L.k+L.gain L.n) =
    L.gain 0+(L.gain L.c+L.gain L.d+L.gain L.j+L.gain L.z)+
      (L.gain L.ξ+L.gain L.β+L.gain L.N+L.gain L.O) at h
  have hw := L.chord_F₁
  have hs := L.saturated
  unfold Layout.gain at h hw hs ⊢
  linarith only [L.first_bound,h,hs,hw,step_left L.uv L.fpos L.fu,step_left L.uv L.ca L.au,
    step_left L.uv L.ξπ L.πu,step_left L.uv L.πb L.bu, step_middle L.ui L.iβ L.βv,
    step_right L.uv L.vj L.jm, step_right L.uv L.vγ L.γj,
    step_right L.uv L.vδ L.δn,
    step_right L.uv L.vd (L.dx.trans L.xk),step_neg L.uv L.vz]

end
end SPR.N9.TwinSlide
