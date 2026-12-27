import SPR.N9.SingleBill.Amounts

/-!
# Eliminate the intermediate pole between the two charges

All denominators are positive by root order. Neither an order between
the two final poles nor strict positivity of any individual width
coefficient enters the argument.
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable {t : Layout}

theorem lean_scale (t : Layout) : t.fifthPrice * t.lean * t.adjusted < t.bill := by
  have hp := mul_pos t.Ip (t.first_pos.trans_le (le_max_left _ t.lastBid))
  have hm := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left t.stretch_gt t.cross_pos)
      t.lean_pos) hp
  rw [bill,fifthPrice,mul_right_comm,div_mul_cancel₀ _ t.adjusted_pos.ne']
  linarith only [hm]

theorem price_side (hf : t.bill < t.available * t.adjusted) :
    t.fifthPrice * (1 - t.roomRate * (1 - t.Y)) * (t.V - t.X) < t.μ * (t.V - t.D) := by
  have hi : t.fifthPrice * t.lean < t.available :=
    (mul_lt_mul_iff_left₀ t.adjusted_pos).mp (t.lean_scale.trans hf)
  have hc : t.Y * (1 - t.roomRate * (1 - t.Y)) ≤ t.lean := by
    rw [t.lean_eq]
    exact le_add_of_nonneg_right (mul_pos (mul_pos (sub_pos.mpr t.Y_lt) t.Hp) t.Kp).le
  have hv := mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left hc t.fifth_pos.le).trans_lt hi) t.Vp
  have he : t.available * t.V = t.μ * (t.V - t.D) := by
    have hp := t.vp'
    rw [available,V]
    field_simp
  rw [he] at hv
  rw [← t.Y_mul]
  linarith only [hv]

theorem combine (hf : t.bill < t.available * t.adjusted)
    (hx : t.paid * t.Z < t.μ * (t.D - t.X)) :
    t.fifthPrice * (1 - t.roomRate * (1 - t.Y)) + t.xFee * t.Z < t.μ := by
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr t.XV)).mp
  rw [add_mul,xFee,mul_right_comm _ t.Z,div_mul_cancel₀ _ (sub_pos.mpr t.XV).ne']
  linarith only [price_side hf,hx]

end SPR.N9.SingleScale.Layout

namespace SPR.N9.SingleBill
open SingleScale
variable (C : Pole44.Chart) (hs : C.row = 6)
include hs

theorem early_late :
    let t := readout C
    t.paid * t.Z < t.μ * (t.D - t.X) := by
  dsimp only [Layout.paid,Layout.premium]
  linarith only [SinglePremium.strong C hs]

theorem joint :
    let t := readout C
    t.fifthPrice * (1 - t.roomRate * (1 - t.Y)) + t.xFee * t.Z < t.μ :=
  Layout.combine (SingleFifth.bound C hs).1 (early_late C hs)

end SPR.N9.SingleBill
end
