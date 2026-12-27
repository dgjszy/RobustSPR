import SPR.N8.High33.Payment
import SPR.N8.High33.Premium

/-!
# Recovering the two positive angular factors from the cleared terms
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem qw : R.q * R.w = R.C + R.w := by
  have he : R.w * (R.q - 1) = R.C := div_mul_cancel₀ _ (sub_pos.mpr H.q1).ne'
  linarith only [he]

theorem Y₁_eq : (R.q - R.i) * R.w = R.Y₁ := by unfold Y₁ Frame.H;linarith only [H.qw]

theorem J₁_eq : R.q * ((R.n + R.C) * R.w) = R.J₁ := by
  rw [J₁, ← H.qw];ring

theorem κJ : R.κ / R.q * R.J₁ = R.C * R.z * R.w := by
  have hn := H.np
  have hc := H.Cp
  have hq := H.qp
  rw [← H.J₁_eq, Frame.κ]
  field_simp

theorem T₁_eq : R.T₁ = 2 * R.J₁ * (1 + R.M₁ / R.q) := by
  have hn := H.np
  have hc := H.Cp
  have hq := H.qp
  rw [T₁, ← H.J₁_eq, M₁, Frame.κ]
  field_simp

theorem E₁_eq : R.E₁ = R.Y₁ * R.e₁ * R.J₁ * R.factorQ := by
  rw [E₁, factorQ, show (R.H + R.B) * R.κ / R.q=(R.H + R.B) * (R.κ / R.q) by ring,
    show R.H * R.e₁ * R.C * R.z * R.w = R.H * R.e₁ * (R.C * R.z * R.w) by ring,
    ← H.κJ, ← H.Y₁_eq]
  have hp := sub_pos.mpr H.iq
  field_simp
  ring

theorem cover_left :
    (1 + R.w) * R.X₁ * R.T₁ * R.e₁ * R.E₁ = R.ℓ * R.coverQ * R.area := by
  rw [H.T₁_eq, H.E₁_eq, coverQ, area, ℓ]
  ring

theorem cover_right :
    R.X₁ * R.e₁ ^ 2 + (R.H * R.e₁ + R.B * R.e₁) * (R.B * R.e₁) =
      R.X₁ * R.e₁ ^ 2 * (1 + R.paidΩ) := by
  have he := H.X₁_pos
  change _ = R.X₁ * R.e₁ ^ 2 * (1 + R.B * (R.H + R.B) / R.X₁)
  field_simp

theorem α_cover (hc : R.C ≤ 1) : R.α * R.coverQ ≤ R.premium := by
  apply le_trans _ (add_le_add (le_refl 1) H.paidΩ_bound)
  have hs := H.paid_test hc
  rw [H.cover_left, H.cover_right] at hs
  rw [α, div_mul_eq_mul_div, div_le_iff₀ (add_pos H.ℓ_pos H.extra_pos)]
  apply le_of_mul_le_mul_right _ H.area_pos
  apply hs.trans
  rw [area]
  exact le_of_eq (by ring)

end Valid

end
end SPR.N8.Tail33
