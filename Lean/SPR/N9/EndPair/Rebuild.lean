import SPR.N9.EndPair.Boost

/-!
# The two numerator packets after multiplication by the actual denominator
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth PairBridge

def prefixJet := C.S C.r*C.S C.s*C.S C.h*C.newCore
def leftDen := C.S C.Y * C.span.X^2 * C.S C.K * C.S C.i
def rightDen := C.S C.Y * C.span.X * C.S C.m * C.S C.i * C.S C.α

variable {T : Jet} {a : ℝ}

theorem rebuild_left (h : T*C.others = const a*C.head*C.assigned) :
    C.leftPay T*C.others =
      const a*C.head*C.prefixJet*(C.S C.ρ*C.S C.π)*C.leftDen := by
  calc
    _ = T*C.others*(C.S C.ρ * (C.S C.m)⁻¹)*(C.span.X * (C.S C.α)⁻¹) := by
      unfold leftPay
      ring
    _ = const a*C.head*C.prefixJet*(C.S C.ρ*C.S C.π)*C.leftDen *
        (C.S C.m*(C.S C.m)⁻¹)*(C.S C.α*(C.S C.α)⁻¹) := by
      rw [h]
      unfold assigned common prefixJet leftDen
      ring
    _ = _ := by rw [C.span.inverse C.mp,C.span.inverse C.αp,mul_one,mul_one]

theorem rebuild_right (h : T*C.others = const a*C.head*C.assigned) :
    C.rightPay T*C.others = const a*C.head*C.prefixJet*C.oddCore*C.rightDen := by
  calc
    _ = T*C.others*(C.S C.ξ * (C.S C.π)⁻¹) := by unfold rightPay; ring
    _ = const a*C.head*C.prefixJet*C.oddCore*C.rightDen*(C.S C.π*(C.S C.π)⁻¹) := by
      rw [h]
      unfold assigned common prefixJet rightDen oddCore
      ring
    _ = _ := by rw [C.span.inverse C.πp,mul_one]

theorem right_ne (i : Bool) : val C.rightDen i ≠ 0 := by
  simp only [rightDen,val_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (C.span.away C.P.Yp i).ne' ((C.pp.trans_le (C.span.lower i)).ne'))
    (C.span.away C.mp i).ne') (C.span.away C.i_p i).ne') (C.span.away C.αp i).ne'

end Chart

end
end SPR.N9.EndPair
