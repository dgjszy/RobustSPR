import SPR.N9.SixthLine.Cost
import SPR.N9.SixthLine.Physical

/-!
# A second test involving only six contacts and the first six weak roots

The fifth width reading and the height at h cancel. The condition has
no polynomial parameters in either physical orientation.
-/
namespace SPR.N9.SixthLine
noncomputable section

theorem eliminate {P S A B C D : ℝ} (hp : 0 < P) (hb : 0 < B) (hd : 0 < D)
    (hi : P * A < S * B) (he : S * D ≤ P * C) : A * D < B * C := by
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_lt_mul_of_pos_right hi hd, mul_le_mul_of_nonneg_right he hb.le]

end
end SPR.N9.SixthLine

namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial SixthLine Terminal.Frame
variable (M : Layout)

theorem upper_at_h : 0 < M.upperSheet.eval (M.D.w 6) := by
  obtain ⟨L, H⟩ := M.obtain_tail
  obtain ⟨hb, hv, hx, hm, _⟩ := M.sixth_order
  have hs := M.ok.mono 4 6 (by decide) (by decide) (by decide)
  have hp := (M.ok.mono 6 7 (by decide) (by decide) (by decide)).trans
    (M.seven.left 7 (by decide) (by decide))
  have hy := hb.trans (hv.trans hx)
  rw [H.reconstruction]
  exact mul_pos (square_pos (M.order_ab.trans hy) hy hm)
    ((mul_pos (mul_pos M.hp (M.lead_pos true true)) (mul_pos (sub_pos.mpr hp)
      (sub_pos.mpr (hp.trans M.order_pq)))).trans (H.lower _ hs.le hp))

/-- The necessary comparison can be checked directly in raw distances. -/
theorem sixth_cost_at (hg : M.sixthSupport) {t : ℝ}
    (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) :
    M.sixthPrice t * M.atV * ((M.D.w 6 - M.five.t) ^ 2 * M.markedSquare (M.D.w 6)) <
    M.atH * t ^ 4 * ((M.five.t - M.fourH.t) ^ 2 * M.markedSquare M.fourH.t) := by
  obtain ⟨L, H⟩ := M.obtain_tail
  obtain ⟨hb, hv, hx, hm, _⟩ := M.sixth_order
  have hy := hb.trans (hv.trans hx)
  have he := H.sixth_height hg
  rw [mul_assoc, mul_assoc (M.upperSheet.eval _)] at he
  exact SixthLine.eliminate M.upper_at_h
    (mul_pos M.atH_pos (pow_pos ((M.ok.wpos 7 (by decide) (by decide)).trans_le ht) 4))
    (mul_pos (sq_pos_of_pos (sub_pos.mpr hx)) (square_pos (M.order_ab.trans hy) hy hm))
    (M.odd_amount ht hp) he

theorem sixth_cost (hg : M.sixthSupport) :
    M.sixthPrice (M.D.w 7) * M.atV * ((M.D.w 6 - M.five.t) ^ 2 * M.markedSquare (M.D.w 6)) <
    M.atH * M.D.w 7 ^ 4 * ((M.five.t - M.fourH.t) ^ 2 * M.markedSquare M.fourH.t) :=
  M.sixth_cost_at hg le_rfl (M.seven.left 7 (by decide) (by decide)).le

end
end SPR.N9.FreePin.Layout
