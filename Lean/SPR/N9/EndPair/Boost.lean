import SPR.N9.EndPair.Share

/-!
# Use the intermediate pole once for each part of the first price
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair RightEven TwinFee PairBridge RightPair Radial

theorem pole_price :
    Rate C.span (C.S C.ρ * (C.S C.m)⁻¹)
      (Desk.e C.P / (C.P.V * (C.q-C.m)) + (C.i-C.ρ) / ((C.q-C.ρ)*(C.q-C.i))) := by
  have a := Rate.ratio (P := C.span) C.im C.mp
  have b := Rate.ratio (P := C.span) C.ρi.le C.i_p
  have h₁ := sub_pos.mpr C.iq
  have h₂ := sub_pos.mpr (C.mp.trans C.pq)
  have h₃ := sub_pos.mpr C.ρq
  have h := Rate.product a b
    (div_nonneg (sub_nonneg.mpr C.im) (mul_pos h₁ h₂).le)
    (div_nonneg (sub_nonneg.mpr C.ρi.le) (mul_pos h₃ h₁).le)
  have he : C.S C.i * (C.S C.m)⁻¹ * (C.S C.ρ * (C.S C.i)⁻¹) =
      C.S C.ρ * (C.S C.m)⁻¹ := by
    calc
      _ = (C.S C.i*(C.S C.i)⁻¹)*(C.S C.ρ*(C.S C.m)⁻¹) := by ring
      _ = _ := by rw [C.span.inverse C.i_p,one_mul]
  rw [← he]
  exact h

theorem bonus :
    C.P.beta C.ρ C.π / (C.q * C.P.V) ≤ (C.i-C.ρ) / ((C.q-C.ρ)*(C.q-C.i)) := by
  have hb : C.P.beta C.ρ C.π ≤ C.i-C.ρ := by
    change C.α + C.i - C.ρ - C.π ≤ _
    linarith only [C.απ]
  have hp := sub_pos.mpr C.iq
  exact (div_le_div_of_nonneg_right hb (mul_pos C.posq hp).le).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr C.ρi.le)
      (mul_pos (sub_pos.mpr C.ρq) hp)
      (mul_le_mul_of_nonneg_right (sub_le_self _ (C.origin.trans C.αρ).le) hp.le))

theorem boost {T : Jet} (h : Rate C.span T (1/(2*C.P.B))) :
    Rate C.span (C.leftPay T) (Lane.boost C.P + C.P.beta C.ρ C.π / (C.q*C.P.V)) := by
  have hp := C.P.Bp
  have hq := C.P.Vp
  have hv := sub_pos.mpr (C.mp.trans C.pq)
  have he : 0 ≤ Desk.e C.P := sub_nonneg.mpr C.im
  have hb := div_pos (sub_pos.mpr C.ρi)
    (mul_pos (sub_pos.mpr C.ρq) (sub_pos.mpr C.iq))
  have hm := Rate.product h C.pole_price (by positivity) (by positivity)
  have hx : Down (C.span.X * (C.S C.α)⁻¹) := by
    simpa [S,Span.shift] using C.span.ratio C.origin.le C.αp
  unfold leftPay
  apply Rate.relax (Price.extra hm (by have := C.span.pos; positivity) hx)
  rw [Lane.boost,show C.P.q = C.q from rfl,show C.P.m = C.m from rfl]
  linarith only [C.bonus]

end Chart

end
end SPR.N9.EndPair
