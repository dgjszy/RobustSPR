import SPR.N9.SingleScale.Last
import SPR.N9.EarlyFour.Joint

/-!
# A cap on the early root ratio from two independent readings

The interpolation compares all four early roots. The second bound uses
the position of the late mark in the first estimate at r.
-/
noncomputable section
namespace SPR.N9.SingleScale

namespace Layout
structure Pressure (t : Layout) : Prop where
  span : t.q * t.s < t.b^2
  cap : t.q * (2 + 2 * (1 - t.q) * t.a / t.b + t.a * t.N) < 1
end Layout

variable (C : Pole44.Chart)

theorem span (hs : C.row = 6) :
    (readout C).q * (readout C).s < (readout C).b^2 := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  let D := C.capture hs L
  have hh := (C.realFifth hs L).rooms h
  have hf := mul_lt_mul_of_pos_right (hh.1.trans hh.2) D.square_pos
  rw [D.mass_double,one_mul] at hf
  change (C.τ - C.r) * (C.τ - C.s) * (C.τ - C.ρ) * (C.τ - C.π) < (C.a - C.τ)^2 * (C.b - C.τ)^2 at hf
  have ht := sub_pos.mpr C.τw
  have ha := sub_pos.mpr (C.τr.trans C.ra)
  have hm := mul_lt_mul (sub_lt_sub_right C.aρ C.τ)
    (sub_le_sub_right C.wπ.le C.τ) ht
    (sub_pos.mpr ((C.τr.trans C.ra).trans C.aρ)).le
  have hr := mul_pos (sub_pos.mpr C.τr) (sub_pos.mpr C.τs)
  change rel C C.r / rel C C.a * rel C C.s < (rel C C.b)^2
  unfold rel
  field_simp
  apply (mul_lt_mul_iff_left₀ ha).mp
  linarith only [hf,mul_lt_mul_of_pos_left hm hr]

theorem scalar {a b r m n : ℝ}
    (hr : 0 < r) (ha : r < a) (hb : a < b) (hm : b < m) (hn : m < n)
    (hp : a * b * m < 2 * ((a - r) * (b - r) * (m - r))) :
    r / a * (2 + 2 * (1 - r / a) * a / b + a * (1 / n)) < 1 := by
  have h₁ := hr.trans ha
  have h₂ := h₁.trans hb
  have h₃ := h₂.trans hm
  have h₄ := h₃.trans hn
  have hh : a * b * n < 2 * ((a - r) * (b - r) * (n - r)) := by
    apply (mul_lt_mul_iff_left₀ h₃).mp
    have hh := mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hb))
    linarith only [mul_lt_mul_of_pos_right hp h₄,
      mul_pos (mul_pos hh hr) (sub_pos.mpr hn)]
  have he : a * b < 2 * ((a - r) * (b - r)) := (OuterOdds.two_small hr ha hb hm hp).2
  field_simp
  linarith only [hh,mul_lt_mul_of_pos_right he hr]

theorem pressure (hs : C.row = 6) : (readout C).Pressure := by
  let t := readout C
  refine ⟨span C hs,scalar t.rp t.ra t.ab (m := rel C C.m)
    (rel_mono C ((C.bc.trans C.cw).trans C.wm)) (rel_mono C ((C.mγ hs).trans C.γν)) ?_⟩
  change rel C C.a * rel C C.b * rel C C.m <
    2 * ((rel C C.a - rel C C.r) * (rel C C.b - rel C C.r) * (rel C C.m - rel C C.r))
  rw [diff,diff,diff]
  have ht := sub_pos.mpr C.τw
  unfold rel
  field_simp
  linarith only [(C.two_prices hs).1]

end SPR.N9.SingleScale
end
