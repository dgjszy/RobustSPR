import SPR.N9.CarrierGap.Fee
import SPR.N9.CarrierGap.Scalar

/-!
# Eliminating the auxiliary quartics from the two pairs and the sixth pin

All remaining root and contact arguments are in the original
chart. Any proved lower bounds p and q for the two late pins work.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open CarrierGap NewtonBound
variable (M : Layout)

/-- The projected rate interval uses six marks and no polynomial coefficients. -/
theorem sixth_projection {p q : ℝ} (hp : M.D.w 7 ≤ p) (hq : M.D.w 7 ≤ q)
    (hp' : p ≤ M.seven.t) (hq' : q ≤ M.sevenH.t) :
    1 < M.sixthRatio p q ∧
    min 0 (1 / (M.D.w 6 - M.five.t) - 2 / M.five.t - poles p q M.five.t) *
        (M.sixthRatio p q - 1) <
      highRate (M.D.w 4) M.fourH.t (M.D.w 3) (M.D.w 5) (M.D.w 7) M.five.t p q := by
  obtain ⟨J, K, H⟩ := M.crossing
  have ht := M.five.right 7 (by decide) (by decide)
  have e := rate_test (c := M.D.w 3) (d := M.D.w 5) (v := M.fourH.t)
    M.width_positive M.five.pos (M.four.left 4 (by decide) (by decide))
    (M.order_uv.trans M.order_vx) ht hp hq hp' hq'
  exact CarrierGap.project H.sixth_positive H.both_windows.2 (H.compare_sixth hp hq hp' hq')
    e.2 e.1

end
end SPR.N9.FreePin.Layout
