import SPR.N9.SingleFifth.Head

/-!
# Transfer all five factors before passing to bounds
-/
noncomputable section
namespace SPR.N9.SingleFifth
open Twelve SPR.N8 SingleScale
variable (C : Pole44.Chart) (hs : C.row = 6) (L : Twin.Pair)

theorem stretch :
    (readout C).stretch = (C.v - C.i) / (C.v - C.u) := by
  change (rel C C.v - rel C C.i) / (rel C C.v - rel C C.u) = _
  rw [diff,diff,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']

theorem lean : (readout C).lean = slack (C.realFifth hs L) := by
  change (rel C C.h - rel C C.v) / rel C C.h * ((rel C C.β - rel C C.v) / rel C C.β) = _
  rw [diff,diff,rel,rel,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne',
    div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
  rfl

theorem initial :
    let t := readout C
    (C.capture hs L).initial * ((C.d - C.v) / (C.d - C.τ)) =
      t.μ * (1 - t.v * t.D) * ((C.τ - C.α) / C.τ) * (C.i - C.τ) := by
  have hu : 1 - (readout C).v * (readout C).D = (C.d - C.v) / (C.d - C.τ) := by
    change 1 - rel C C.v * (1 / rel C C.d) = _
    rw [mul_one_div,rel,rel,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
    have hp := sub_pos.mpr (C.τw.trans (C.wu.trans (C.uv.trans C.vd)))
    field_simp
    ring
  dsimp only
  rw [hu,mass_eq]
  change OuterOdds.mass C * ((C.τ - C.α) / C.τ) * (C.i - C.τ)*_ = _
  ac_rfl

theorem limit :
    let t := readout C
    t.I * max t.firstBid t.lastBid < late (C.realFifth hs L) / (C.i - C.τ) := by
  let t := readout C
  have he := mul_lt_mul_of_pos_left (bids C hs L) t.Ip
  refine he.trans_eq ?_
  change 1 / rel C C.i * (late (C.realFifth hs L) / (C.w - C.τ)) = _
  rw [mul_comm,mul_one_div,rel,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']

theorem quote (h : (C.capture hs L).Live) :
    let t := readout C
    (C.realFifth hs L).head * t.stretch * t.lean * (t.I * max t.firstBid t.lastBid) <
      t.μ * (1 - t.v * t.D) * ((C.τ - C.α) / C.τ) := by
  let t := readout C
  have hv := mul_pos (mul_pos (head_pos (C.realFifth hs L))
    (one_pos.trans t.stretch_gt)) t.lean_pos
  apply (mul_lt_mul_of_pos_left (limit C hs L) hv).trans
  have he := price (C.realFifth hs L) h
  change (C.realFifth hs L).head * ((C.v - C.i) / (C.v - C.u)) * slack (C.realFifth hs L)*
    late (C.realFifth hs L) < (C.capture hs L).initial * ((C.d - C.v) / (C.d - C.τ)) at he
  rw [initial] at he
  dsimp only [t]
  rw [stretch,lean C hs L,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr C.τi)]
  exact he

end SPR.N9.SingleFifth
end
