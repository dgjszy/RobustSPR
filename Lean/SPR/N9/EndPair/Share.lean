import SPR.N9.EndPair.Source
import SPR.N9.Radial.Square

/-!
# One and the same denominator for both charges
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair RightEven TwinFee PairBridge RightPair Radial

theorem moved : Lane.Shift C.P := by
  change (C.Y-C.i+(C.Y-C.i)+C.i)*(C.m-C.i) = (C.Y-C.i)^2
  linarith only [C.m_eq]

theorem αp : C.α < C.p := C.P.αp
theorem i_p : C.i < C.p := C.P.ip
theorem mp : C.m < C.p := C.P.mp
theorem πp : C.π < C.p := C.πi.trans C.i_p
theorem ρi : C.ρ < C.i := C.ρc.trans (C.cπ.trans C.πi)
theorem απ : C.α < C.π := C.αρ.trans (C.ρc.trans C.cπ)

def leftPay (T : Jet) :=
  T * (C.S C.ρ * (C.S C.m)⁻¹) * (C.span.X * (C.S C.α)⁻¹)
def rightPay (T : Jet) := T * (C.S C.ξ * (C.S C.π)⁻¹)

theorem right_falls {T : Jet} (h : Down T) : Down (C.rightPay T) :=
  h.mul (C.span.ratio C.ξπ.le C.πp)

theorem shares (T : Jet) :
    C.P.compatible (C.rightPay T) (C.P.evalP C.ρ C.π) (RightPair.scale C.span (C.leftPay T) C.ξ) := by
  unfold Frame.compatible Frame.evalP RightPair.scale rightPay leftPay
  simp only [val_mul,val_inv,Span.val_shift,Span.val_X,Span.high]
  change val T true*((C.q-C.ξ)*(C.q-C.π)⁻¹)*(C.q-C.i)*
      ((C.q-C.ρ)*(C.q-C.π)/((C.q-C.α)*(C.q-C.i))) =
    val T true*((C.q-C.ρ)*(C.q-C.m)⁻¹)*(C.q*(C.q-C.α)⁻¹)*(C.q-C.ξ)/C.q*(C.q-C.m)
  have := sub_pos.mpr C.πq
  have := sub_pos.mpr C.iq
  have := sub_pos.mpr C.αq
  have := sub_pos.mpr (C.mp.trans C.pq)
  have := C.posq
  field_simp

end Chart

end
end SPR.N9.EndPair
