import SPR.N9.Radial.Discount

/-!
# The first affine test uses the same polynomial deficit
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

def moved (l : Bool) (A B : ℝ) :=
  0 ≤ (due P l A B - base P l * B * P.q^2) * 2 * P.V * P.g^2 * P.h *
    v P * E P * P.L * P.V +
    base P l * B * (2 * P.V * P.g^2 * v P * D P^2 + P.q^2 * P.d * t P * v P * E P) *
      vol P * P.V -
    base P l * P.q^2 * P.d * (A - B * P.g^2) *
      (P.h * P.V * P.L * v P - P.U * (t P * P.V * P.L + j P * u P * P.d)) * 2 * E P

theorem price (he : Shift P) (l : Bool) {A B : ℝ} (hb : 0 < B)
    (hc : moved P l A B) :
    expense₁ P (A/B) ≤ reading P l (A/B) := by
  have h₀ : 0 < base P l := mul_pos (mul_pos (wp P l) (den_pos P he l)) (mid P l)
  have h₁ := hE P
  have h₂ := P.Vp
  have h₃ := P.Lp
  have h₄ := P.hp
  have h₅ := Desk.gp P
  have h₆ := vp P
  rw [moved,due_eq P he l hb,← exact_t,← show E P * Desk.e P = _ from he,rem,deficit] at hc
  apply le_of_mul_le_mul_left _ (show 0 < base P l * B * 2 * P.V * P.g^2 * P.h *
    v P * E P * P.L * P.V by positivity)
  apply sub_nonneg.mp
  convert hc using 1
  rw [expense₁,drift]
  field_simp
  ring

end Lane

end
end SPR.N9.Radial
