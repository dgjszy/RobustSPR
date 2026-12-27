import SPR.N9.Radial.Square

/-!
# The complete first fixed-gain inequality
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

/-- This uses the physical shift and lower spacing, with no cut in b. -/
theorem fixed (he : Shift P) (hs : spaced P) (hf : Table.floor P ≤ Desk.area P) :
    Desk.value P 1 (boost P) ≤ Desk.fee₀ P := by
  have h₀ := good P he hs
  have h₁ := mul_le_mul_of_nonneg_right (gain_lower P false) (sub_nonneg.mpr hf)
  rw [← increment] at h₁
  have h₃ := boost_bound P
  rw [div_eq_mul_inv] at h₀ h₁ h₃
  have h₂ : P.q^2 * (1 - boost P * Desk.t P) ≤ bill P false (Desk.area P) (Desk.a P) := by
    linarith only [h₀,h₁,h₃]
  rw [actual] at h₂
  rw [Desk.value,Desk.fee₀,le_div_iff₀ (mul_pos P.qp P.qp)]
  change _ ≤ u P * P.U * P.fee (rate P false) (Table.start P false)
  linarith only [h₂]

end Lane

end
end SPR.N9.Radial
