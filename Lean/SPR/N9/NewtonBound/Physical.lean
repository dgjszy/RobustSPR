import SPR.N9.NewtonBound.Interval
import SPR.N9.NewtonBound.Log
import SPR.N9.CrossedPrice.Physical

/-!
# Coupled two-sided estimates at the first and sixth physical pins

Both bounds retain the same reference height. This height comes
from the lower spectrum at h, with no approximation of either width.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open NewtonBound PinCone Polynomial Set

variable (M : Layout)

def logPrice := NewtonBound.slope (M.D.w 3) (M.D.w 5) M.four.t M.fourH.t
  (M.D.w 7) M.seven.t M.sevenH.t (M.D.W false)

def signedWindow (J : ℝ[X]) (t : ℝ) :=
  Window M.seven.t M.sevenH.t (M.D.w 6) t (M.meter J (M.D.w 6)) (M.meter J t)
    (M.meter J t * M.logPrice t)

namespace Crossing
variable {M} {J K : ℝ[X]} (H : M.Crossing J K)
include H

theorem read_window {t : ℝ} (h : M.along J t) (ht : 0 < t) (hh : t < M.D.w 6) :
    M.signedWindow J t := by
  obtain ⟨R, hr, er⟩ := H.bounded
  obtain ⟨a, U, _, hu, eu⟩ := H.same
  have he := eu _ M.hh_mem
  rw [sub_self, zero_mul, add_zero] at he
  change M.meter J (M.D.w 6) = a at he
  have hj := hh.trans (M.ok.mono 6 7 (by decide) (by decide) (by decide))
  have hv := M.seven.left 7 (by decide) (by decide)
  have hd := ratio_rate h H.early.sheet.degree (M.ok.pos false _ ht) hj hv M.order_pq
  exact directions ⟨ht, hj.trans hv⟩ hh hu hr
    (fun x hx => by rw [he]; exact eu x hx) er hd

/-- Both estimates use one and the same pair of squared factors. -/
theorem both_windows : M.signedWindow J M.first.t ∧ M.signedWindow J M.five.t := by
  obtain ⟨ha, hb⟩ := M.early_late H.early
  exact ⟨H.read_window ha M.first.pos (M.first.right 6 (by decide) (by decide)),
    H.read_window hb M.five.pos (M.five.right 6 (by decide) (by decide))⟩

end Crossing
end
end SPR.N9.FreePin.Layout
