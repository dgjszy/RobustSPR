import SPR.N9.RightEven.Readings

/-!
# The relative price is strictly greater than one
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair TwinFee PairJet

namespace Frame

variable (P : Frame)

theorem relative (ρ π : ℝ) :
    P.V * P.evalP ρ π = P.V + P.beta ρ π + P.theta ρ π / (P.V + P.I) := by
  have hx := sub_pos.mpr (P.αp.trans P.lt)
  have hv := P.Vp
  rw [evalP,show P.V + P.I = P.q - P.α by unfold V I; ring]
  field_simp
  unfold V beta theta
  ring

namespace Readings
variable {P : Frame} {ρ π : ℝ} {L : Rates} (H : Readings P ρ π L)
include H

theorem positive (hr : P.α < ρ) (ht : P.α < π) : 0 < P.beta ρ π := by
  have th : 0 < P.theta ρ π := mul_pos (sub_pos.mpr hr) (sub_pos.mpr ht)
  have hn := L.hb
  rw [H.middle] at hn
  have hx := mul_pos (add_pos P.dp P.Ip) th
  have hm : 0 < P.M * (P.d * P.beta ρ π - P.theta ρ π) := by linarith only [hn,hx]
  have hy := pos_of_mul_pos_right hm P.Mp.le
  exact pos_of_mul_pos_right (th.trans (sub_pos.mp hy)) P.dp.le

theorem above (hr : P.α < ρ) (ht : P.α < π) : 1 < P.evalP ρ π := by
  apply lt_of_mul_lt_mul_left _ P.Vp.le
  rw [P.relative,mul_one]
  exact (lt_add_of_pos_right _ (H.positive hr ht)).trans
    (lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hr)
      (sub_pos.mpr ht)) (add_pos P.Vp P.Ip)))

end Readings
end Frame

end
end SPR.N9.RightEven
