import SPR.N9.SixthLine.Late

/-!
# A variable lower estimate for the fifth height

Both estimates are made in the same upper and lower spectra.
The coefficient c can be decreased while keeping the test point fixed.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial SixthLine
variable (M : Layout) {t c : ℝ}

def covers (c t : ℝ) :=
  c * M.markedSquare M.fourH.t * (M.atH * t ^ 4) ≤
    M.markedSquare (M.D.w 6) * (M.sixthPrice t * M.atV)

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L)
include H

theorem line_height (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) (hc : M.covers c t) :
    c * L.eval (M.D.w 6) <
      L.eval M.fourH.t - (M.D.w 6 - M.fourH.t) * M.sixthProduct M.fourH.t := by
  obtain ⟨hb, hv, hx, hm, _⟩ := M.sixth_order
  have hsq : 0 < M.markedSquare M.fourH.t :=
    square_pos (M.order_ab.trans hb) hb (hv.trans (hx.trans hm))
  have hj := mul_pos M.atH_pos (pow_pos ((M.ok.wpos 7 (by decide) (by decide)).trans_le ht) 4)
  have he := M.odd_amount ht hp
  rw [H.reconstruction, H.sixth_read hb (hv.trans hx).le] at he
  change M.markedSquare _ * _ * _ < _ at he
  have hl := H.bound.nonneg _ (M.ok.wpos 6 (by decide) (by decide)).le
  apply lt_of_mul_lt_mul_right _ (mul_pos hsq hj).le
  unfold covers at hc
  linarith only [he, mul_le_mul_of_nonneg_left hc hl]

end Tail
end
end SPR.N9.FreePin.Layout
