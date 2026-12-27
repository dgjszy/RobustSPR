import SPR.N9.PinCone.Collect
import SPR.N9.PinCone.Invoice
import SPR.N9.TerminalGap.Price

/-!
# A necessary inequality on the six retained rows

After removing the early point of the fourth cell and both terminal
pins, the test point and the price use only the six original readings.
No assumption on which of the two ends was shifted occurs here.
-/
namespace SPR.N9.FreePin.Layout.Tail
open Polynomial Shift PinCone TerminalGap
noncomputable section
variable {M : Layout} {L : ℝ[X]} (H : M.Tail L)
include H

theorem upper_radius {z Y : ℝ} (hs : M.D.w 4 ≤ z) (hj : z ≤ M.D.w 7)
    (hu : L.eval z ≤ L.coeff 2 * (M.D.w 7 - z + Y) ^ 2) :
    (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7) ≤ Y ^ 2 := by
  exact le_of_not_gt (fun h => (not_lt.mpr hu) (H.cost hs hj h))

/-- Every earlier retained location z gives a bound valid at every
trial location t between the fifth pin and the third weak cubic root. -/
theorem six {z t Y : ℝ} (hs : M.D.w 4 ≤ z) (hj : z ≤ M.D.w 7)
    (hy : 0 < Y) (hu : L.eval z ≤ L.coeff 2 * (M.D.w 7 - z + Y) ^ 2)
    (hv : M.fourH.t < t) (ht : t < M.D.w 7) :
    let s := M.D.w 4
    let v := M.fourH.t
    let j := M.D.w 7
    let F := (M.D.P true).coeff 4 * (t - M.D.w 2) * (t - s) *
      (M.D.w 8 - t) * (M.D.W true).eval t
    M.upperSheet.eval j < L.coeff 2 * (Y ^ 4 * ((j - s) * (j - v)) ^ 2) +
      (M.D.w 6 - v) * F * ((j - v) / (t - v)) ^ 3 * (Y / (Y + (j - t))) ^ 4 := by
  have hp := M.seven.left 7 (by decide) (by decide)
  have hw := M.four.left 4 (by decide) (by decide)
  have hh := M.fourH.right 6 (by decide) (by decide)
  have hs' := hw.trans (M.order_uv.trans hv)
  have hr := (M.ok.mono 2 4 (by decide) (by decide) (by decide)).trans hs'
  have hl := ht.trans (M.ok.mono 7 8 (by decide) (by decide) (by decide))
  have hf := mul_pos (mul_pos (mul_pos (mul_pos M.ok.lead (sub_pos.mpr hr))
    (sub_pos.mpr hs')) (sub_pos.mpr hl)) (M.ok.pos true t (M.fourH.pos.trans hv))
  dsimp only
  rw [H.reconstruction]
  exact PinCone.collect hw M.order_uv hv ht hh hp (hp.trans M.order_pq)
    H.positive hf hy (H.upper_radius hs hj hu) (H.trial_price ⟨hv,ht.trans hp⟩)

end
end SPR.N9.FreePin.Layout.Tail
