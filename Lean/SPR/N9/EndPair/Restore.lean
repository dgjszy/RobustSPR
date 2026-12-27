import SPR.N9.EndPair.Rebuild
import SPR.N9.PairBridge.Charge

/-!
# The two charges exactly reconstruct the odd and even summands
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair RightEven PairJet PairWidth PairBridge RightPair
variable {T : Jet} {a : ℝ}

theorem invert_X : C.span.X * C.span.X⁻¹ = 1 := by
  simpa [Span.shift] using C.span.inverse C.pp

theorem invert_left :
    C.leftDen * ((C.S C.Y)⁻¹ * (C.span.X⁻¹)^2 * (C.S C.K)⁻¹ * (C.S C.i)⁻¹) = 1 := by
  calc
    _ = (C.S C.Y * (C.S C.Y)⁻¹)*(C.span.X * C.span.X⁻¹)^2*
        (C.S C.K * (C.S C.K)⁻¹)*(C.S C.i * (C.S C.i)⁻¹) := by unfold leftDen; ring
    _ = 1 := by
      rw [C.span.inverse (show C.Y < C.span.p from C.P.Yp),C.invert_X,
        C.span.inverse C.Kp,C.span.inverse C.i_p]
      norm_num

theorem restore_left (h : T*C.others = const a*C.head*C.assigned) :
    Desk.leg C.P C.Dₒ C.K (C.leftPay T)*C.others =
      const a*C.head*C.prefixJet*(C.evenCore*C.S C.δ)*jet C.span C.Dₒ := by
  change C.S C.δ*(C.leftPay T*(C.S C.γ*(C.S C.Y)⁻¹))*
    (jet C.span C.Dₒ * (C.span.X⁻¹)^2 * (C.S C.K)⁻¹ * (C.S C.i)⁻¹) * C.others = _
  calc
    _ = C.leftPay T*C.others * (C.S C.γ*C.S C.δ*jet C.span C.Dₒ) *
        ((C.S C.Y)⁻¹ * (C.span.X⁻¹)^2 * (C.S C.K)⁻¹ * (C.S C.i)⁻¹) := by ring
    _ = _ := by
      rw [C.rebuild_left h,mul_right_comm _ C.leftDen,mul_assoc,C.invert_left,mul_one]
      unfold evenCore
      ring

theorem restore_right {L : Rates} (he : C.E = C.P.expand L)
    (h : T*C.others = const a*C.head*C.assigned) :
    C.P.packet (C.rightPay T) L*C.others =
      const a*C.head*C.prefixJet*(C.oddCore*C.S C.N*(-C.S C.W))*jet C.span C.E := by
  apply SecPair.remove C.right_ne
  have hr : C.P.packet (C.rightPay T) L * C.rightDen =
      jet C.span C.E * (C.S C.N * (C.rightPay T * (-C.S C.W))) := by
    rw [he]
    exact C.P.clear _ L
  rw [mul_right_comm,hr]
  calc
    _ = jet C.span C.E * C.S C.N * (-C.S C.W) * (C.rightPay T*C.others) := by ring
    _ = _ := by rw [C.rebuild_right h]; ring

end Chart

end
end SPR.N9.EndPair
