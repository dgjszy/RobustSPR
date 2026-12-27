import SPR.N9.SingleFifth.Unit

/-!
# Two simultaneous prices with a common shift error
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)
def bill := t.cross * t.stretch * t.lean * (t.I * max t.firstBid t.lastBid)
def available := t.μ * (1 - t.v * t.D)

theorem available_pos : 0 < t.available := by
  unfold available D
  rw [mul_one_div]
  exact mul_pos t.mp (sub_pos.mpr ((div_lt_one (one_pos.trans t.dp)).mpr t.vd))

theorem bill_pos : 0 < t.bill :=
  mul_pos (mul_pos (mul_pos t.cross_pos (one_pos.trans t.stretch_gt)) t.lean_pos)
    (mul_pos t.Ip (t.first_pos.trans_le (le_max_left _ _)))

end SPR.N9.SingleScale.Layout

namespace SPR.N9.SingleFifth
open Twelve SPR.N8 SingleScale
variable (C : Pole44.Chart) (hs : C.row = 6)

theorem bill (L : Twin.Pair) (h : (C.capture hs L).Live) :
    (readout C).bill < (readout C).available * (1 + shift C) := by
  let t := readout C
  have hp := mul_pos (one_pos.trans t.stretch_gt) t.lean_pos
  have hu := mul_pos t.Ip (t.first_pos.trans_le (le_max_left _ t.lastBid))
  have ht := div_pos (sub_pos.mpr C.ατ) C.τp
  have hv : t.bill * ((C.τ - C.α) / C.τ) <
      ((C.realFifth hs L).head * t.stretch * t.lean * (t.I * max t.firstBid t.lastBid)) * (1 + shift C) := by
    have hg := mul_lt_mul_of_pos_right (head C hs L) (mul_pos hp hu)
    change t.cross * _ * _ < _ at hg
    unfold Layout.bill
    linarith only [hg]
  apply (mul_lt_mul_iff_left₀ ht).mp
  refine hv.trans ((mul_lt_mul_of_pos_right (quote C hs L h)
    (add_pos one_pos (shift_pos C))).trans_eq ?_)
  rw [Layout.available]
  ac_rfl

include hs in
theorem displacement :
    let t := readout C
    shift C < t.offset / t.v ∧ t.offset / t.v < t.supplement := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  let t := readout C
  have hh := (SingleChord.shifted C hs L).2
  have ht := sub_pos.mpr (C.τw.trans (C.wu.trans C.uv))
  have hv := one_pos.trans t.vp
  constructor
  · have hd : shift C < SingleChord.moved C / t.v := by
      change -C.ε / C.v < -C.ε / (C.w - C.τ) / rel C C.v
      rw [rel,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
      exact div_lt_div_of_pos_left (neg_pos.mpr C.ordered) ht (sub_lt_self _ C.τp)
    exact hd.trans (div_lt_div_of_pos_right hh hv)
  · exact (div_lt_iff₀ hv).mpr (t.limit.trans (mul_lt_mul_of_pos_left t.uv t.supplement_pos))

include hs in
theorem bound :
    let t := readout C
    t.bill < t.available * (1 + t.offset / t.v) ∧ t.bill < t.available * (1 + t.supplement) := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  have he := bill C hs L h
  obtain ⟨hv,hu⟩ := displacement C hs
  have hp := (readout C).available_pos
  exact ⟨he.trans (mul_lt_mul_of_pos_left (add_lt_add_right hv 1) hp),
    he.trans (mul_lt_mul_of_pos_left (add_lt_add_right (hv.trans hu) 1) hp)⟩

end SPR.N9.SingleFifth
end
