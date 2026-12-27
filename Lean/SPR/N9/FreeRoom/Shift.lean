import SPR.N9.FreeRoom.Spacing

/-!
# Eliminate the odd gap between the two product tests
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem ω_product :
    C.ω ^ 2 * (C.k + (C.n - C.ξ)) < C.oddGap * (C.k - C.ξ) * (C.n - C.ξ) := by
  have hh := mul_lt_mul_of_pos_left (C.ωz.trans C.zη) C.origin
  rw [sq]
  exact (mul_lt_mul_of_pos_right hh (add_pos (C.vpos.trans C.vk) (sub_pos.mpr C.ξn))).trans_le
    C.odd_product_prefix

theorem ω_room :
    C.ω ^ 2 * C.k < C.oddRoom * (C.n - C.K) * (C.n - C.ξ) := by
  have hp := C.vpos.trans C.vk
  have h := sub_pos.mpr C.ξn
  apply lt_of_mul_lt_mul_right _ (add_pos hp h).le
  linarith only [mul_lt_mul_of_pos_right C.ω_product hp,
    mul_le_mul_of_nonneg_right C.odd_room_prefix h.le]

theorem ω_joint :
    C.ω ^ 2 * ((C.n - C.z) * (C.n - C.ξ) + (C.k - C.K) * (C.n - C.ξ + (C.k - C.z))) <
      (C.k - C.K) * (C.n - C.K) * (C.k - C.ξ) * (C.n - C.ξ) := by
  have h := mul_lt_mul_of_pos_right C.ω_product (sub_pos.mpr C.Kn)
  have hh := mul_lt_mul_of_pos_right C.ω_room (sub_pos.mpr C.ξk)
  unfold oddRoom at hh
  have hi := mul_pos (pow_pos C.origin 2) (mul_pos C.zpos
    (add_pos (sub_pos.mpr C.ξn) (sub_pos.mpr C.Kk)))
  linarith only [h,hh,hi]

theorem ω_floor :
    C.ω * (C.ξ - C.z) < C.oddGap * (C.v - C.z) :=
  C.strict_gap.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right C.Kv C.z) C.oddGap_pos)

theorem ω_harmonic :
    C.ω * ((C.v - C.z) + (C.ξ - C.z)) < (C.ξ - C.z) * (C.v - C.z) := by
  have hh := C.ω_floor
  unfold oddGap at hh
  linarith only [hh,mul_pos (sub_pos.mpr C.zη) (sub_pos.mpr C.zv)]

theorem ω_square :
    C.ω ^ 2 < (C.k - C.K) * (C.v - C.z - C.ω) :=
  C.gap_square.trans (mul_lt_mul_of_pos_right
    (by linarith only [show 0 < C.k - C.K - C.oddGap from C.room_pos]) (sub_pos.mpr C.ωv))


end SPR.N9.FreePin.Layout
end
