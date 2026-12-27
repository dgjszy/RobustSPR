import SPR.N9.EndPair.Match
import SPR.N9.HighBill.Gate

/-!
# Both lower bounds on the ordinary odd width budget
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem remote_gap : (C.q-C.γ)^2 < (C.N-C.γ)*(C.W-C.γ) := by
  have h : C.Z C.γ+(C.W-C.q)⁻¹ < C.Z C.N := by
    have hp := C.Zlt (C.ip.trans C.iY) C.Yq
    linarith only [C.price,hp]
  unfold Z at h
  have hn := sub_pos.mpr (C.Nδ.trans C.δq)
  have hg := sub_pos.mpr C.γq
  have hw := sub_pos.mpr C.qW
  field_simp at h
  linarith only [h]

theorem allowance : HighBill.Table.floor C.P ≤ PairBridge.Desk.area C.P :=
  max_le C.floor1 C.remote_gap.le

theorem spacing : (C.q-C.γ)*(C.q-C.N) ≤ (C.N-C.γ)*(C.W-C.q) := by
  linarith only [C.remote_gap]

end Chart

end
end SPR.N9.EndPair
