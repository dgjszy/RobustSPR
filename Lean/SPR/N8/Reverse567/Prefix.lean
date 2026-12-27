import SPR.N8.Reverse567.Order

/-!
# Prefix product and the first shortfall

At the two true upper roots, E(t)/t increases while the two lower
tail factors decrease. This avoids a divided-difference argument.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

include H

theorem Data.balance : B.f * B.ρ * B.π * B.γ * B.δ = B.α * B.i * B.Y * B.O := by
  simpa [E,Layout.highE,Layout.lowE,mul_assoc,sub_eq_zero] using H.zero

theorem Data.prefix : B.ρ * B.π < B.α * B.i := by
  have he := H.em B.ρp B.ρπ
  simp only [E,Layout.highE,Layout.lowE,sub_self,mul_zero,zero_mul,zero_sub] at he
  have ht : (B.Y-B.π)*(B.O-B.π) < (B.Y-B.ρ)*(B.O-B.ρ) := by
    have hy := sub_pos.mpr B.πY
    have ho := sub_pos.mpr B.πO
    have hp := sub_pos.mpr B.ρY
    gcongr <;> exact B.ρπ
  have hs : (B.ρ-B.α)*(B.i-B.ρ)*B.π < (B.π-B.α)*(B.i-B.π)*B.ρ := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr B.πY) (sub_pos.mpr B.πO)).le
    have hw := mul_lt_mul_of_pos_left ht
      (mul_pos (mul_pos (sub_pos.mpr B.αρ) (sub_pos.mpr B.ρi)) B.πp)
    linarith only [hw,he]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr B.ρπ).le
  linarith only [hs]

theorem Data.tail : B.Y * B.O < B.f * B.γ * B.δ := by
  apply lt_of_mul_lt_mul_left _ (mul_pos B.ρp B.πp).le
  linarith only [mul_lt_mul_of_pos_right H.prefix (mul_pos B.Yp B.Op),H.balance]

theorem Data.first : B.ρ - B.α < B.i - B.π := by
  apply lt_of_mul_lt_mul_left _ B.αp.le
  linarith only [mul_pos (sub_pos.mpr B.αρ) (sub_pos.mpr (B.αρ.trans B.ρπ)),H.prefix]

theorem Data.shortfall :
    B.f * (B.π - B.a) * (B.γ - B.a) * (B.δ - B.a) * B.ρ <
    B.α * (B.i - B.a) * (B.Y - B.a) * (B.O - B.a) := by
  have he := H.em B.ap B.aρ
  simp only [E,Layout.highE,Layout.lowE,sub_self,mul_zero,zero_mul,zero_sub] at he
  have ht : (B.i-B.ρ)*(B.Y-B.ρ)*(B.O-B.ρ) < (B.i-B.a)*(B.Y-B.a)*(B.O-B.a) := by
    have hi := sub_pos.mpr B.ρi
    have hy := sub_pos.mpr B.ρY
    have ho := sub_pos.mpr B.ρO
    have hi' := sub_pos.mpr B.ai
    have hy' := sub_pos.mpr B.aY
    gcongr <;> exact B.aρ
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.aρ).le
  linarith only [mul_lt_mul_of_pos_left ht (mul_pos (sub_pos.mpr B.αρ) B.ap),he]

end Frame

end
end SPR.N8.Reverse567
