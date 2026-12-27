import SPR.N9.PoleHeight.Physical
import SPR.N9.TwelveSingle.Live
import SPR.N9.Pole44.Separation
import SPR.N9.ChordFree.Join

/-!
# The pole bound in both orientations

In Single the translated four - root chord gives the displacement.
The free chart has the same bound under a separate sum condition.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

variable (C : Chart)

/-- Both Single orientations have the strict first-pole budget. -/
theorem pole_bill (hs : C.row = 6) :
    (C.c - C.r) * (C.s - C.c) * (C.c - C.ρ) * (C.π - C.c) < (C.c - C.a) ^ 2 * (C.c - C.b) ^ 2 := by
  obtain ⟨L, h, _⟩ := C.real_live hs
  have hsum : 2 * (C.a + C.b) ≤ C.r + C.s + C.ρ + C.π := by
    linarith only [C.separation, C.aρ, C.bc.trans (C.cw.trans (C.wξ.trans C.ξπ))]
  have hh := h.pole_cost C.γj hsum
  change (C.c - C.r) * (C.c - C.s) * (C.c - C.ρ) * (C.c - C.π) <
    (C.a - C.c) ^ 2 * (C.b - C.c) ^ 2 at hh
  linarith only [hh]

/-- The actual fourth position comes strictly before the same ceiling. -/
theorem fourth_bill (hs : C.row = 6) :
    (C.c - C.r) * (C.s - C.c) * (C.c - C.ρ) * (C.w - C.c) < (C.c - C.a) ^ 2 * (C.c - C.b) ^ 2 := by
  have hr := C.ra.trans (C.ab.trans C.bc)
  have hp := (C.ρη.trans C.ηb).trans C.bc
  have hc := mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (C.cw.trans C.ws)))
    (sub_pos.mpr hp)
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right (C.wξ.trans C.ξπ) _) hc).trans
    (C.pole_bill hs)

end
end SPR.N9.Pole44.Chart

namespace SPR.N9.FreePin.Layout.Tail
noncomputable section
open Polynomial

/-- The free chart uses its actual translation. The displacement hypothesis
is explicit and makes no claim of a fourth position in the third cell. -/
theorem pole_bill {M : Layout} {R : ℝ[X]} (H : M.Tail R)
    (hsum : 2 * (M.a + M.b) ≤ M.r + M.s + M.ρ + M.π) :
    (M.c - M.r) * (M.s - M.c) * (M.c - M.ρ) * (M.π - M.c) < (M.c - M.a) ^ 2 * (M.c - M.b) ^ 2 := by
  obtain ⟨L, h, _⟩ := H.compare
  have ht : 2 * ((M.a - M.ω) + (M.b - M.ω)) ≤
      (M.r - M.ω) + (M.s - M.ω) + (M.ρ - M.ω) + (M.π - M.ω) :=
    by linarith only [hsum]
  have he := h.pole_cost (sub_lt_sub_right (M.γn.trans (M.ny.trans M.yj)) M.ω) ht
  simp only [Twelve.Frame.earlySquare, Twelve.Frame.earlyFour, EarlyFour.value, moved,
    sub_sub_sub_cancel_right] at he
  linarith only [he]

end
end SPR.N9.FreePin.Layout.Tail
