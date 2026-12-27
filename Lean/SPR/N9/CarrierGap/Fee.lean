import SPR.N9.CarrierGap.Ratios
import SPR.N9.CarrierGap.Source

/-!
# An upper bound on the ratio at h and x

It uses only the given upper and lower locations for the poles.
The amplitude and both polynomial values cancel together.
-/
namespace SPR.N9.CarrierGap
noncomputable section
variable {T U a C R x y F : ℝ}

theorem eliminate (ha : 0 < a) (hf : 0 < F) (hc : 0 < C) (hu : 0 < U)
    (h₁ : T < F * U * C) (h₂ : x / y ≤ R) (hx : 0 < x) (hy : 0 < y) :
    T / y < (a * U / x) * (F * C / a * R) := by
  calc
    _ < F * U * C / y := div_lt_div_of_pos_right h₁ hy
    _ = a * U / x * (F * C / a * (x / y)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)

end
end SPR.N9.CarrierGap

namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial CarrierGap
variable (M : Layout)

/-- Upper ratio from six physical marks and the first six weak roots. -/
def sixthRatio (p q : ℝ) :=
  M.paymentAt p * M.atH / M.lossAt M.five.t *
    CarrierGap.ratio (M.D.w 4) M.fourH.t p q M.five.t (M.D.w 6)

namespace Crossing
variable {M} {J K : ℝ[X]} (H : M.Crossing J K)
include H

theorem sixth_positive : 0 < M.meter J M.five.t := by
  rw [H.physical _ M.order_vx, M.lower_x]
  exact div_pos (mul_pos M.lossAt_pos (M.oddAt_pos M.five.pos))
    (mul_pos (before M.order_uv M.order_vx) (PinCone.regular M.order_pq
      (M.five.right 7 (by decide) (by decide) |>.trans (M.seven.left 7 (by decide) (by decide)))))

theorem compare_sixth {p q : ℝ} (hp : M.D.w 7 ≤ p) (hq : M.D.w 7 ≤ q)
    (hp' : p ≤ M.seven.t) (hq' : q ≤ M.sevenH.t) :
    M.meter J (M.D.w 6) < M.meter J M.five.t * M.sixthRatio p q := by
  have hj := M.ok.mono 6 7 (by decide) (by decide) (by decide)
  have hx := M.five.right 6 (by decide) (by decide)
  have hu := M.order_vx.trans hx
  have hr := CarrierGap.compare (M.four.left 4 (by decide) (by decide)).le
    M.order_uv M.order_vx hx (hj.trans_le hp) (hj.trans_le hq) hp' hq'
  rw [CarrierGap.ratio_eq M.four.t] at hr
  have hh := M.ok.wpos 6 (by decide) (by decide)
  have hf : 0 < M.paymentAt p := add_pos (div_pos (pow_pos hh _) (pow_pos M.five.pos _))
    (div_pos (pow_pos ((hh.trans hj).trans_le hp) _) (M.payment_pos hp))
  rw [H.physical _ hu, H.physical _ M.order_vx, M.lower_x]
  exact eliminate M.lossAt_pos hf M.atH_pos (M.oddAt_pos M.five.pos)
    (M.lower_cost hp hp') hr
    (mul_pos (before M.order_uv M.order_vx)
      (PinCone.regular M.order_pq ((hx.trans hj).trans_le (hp.trans hp'))))
    (mul_pos (before M.order_uv hu) (PinCone.regular M.order_pq (hj.trans_le (hp.trans hp'))))

end Crossing
end
end SPR.N9.FreePin.Layout
