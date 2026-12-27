import SPR.N9.Relocate.Probe

/-!
# Travel from the exchanged roots to the late pair
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem ηi : C.η < C.i := C.ηu.trans C.ui
theorem ik : C.i < C.k := C.iK.trans (C.Kv.trans (C.vd.trans (C.dx.trans C.xk)))
theorem Yn : C.Y < C.n := C.Yγ.trans C.γn
theorem nO : C.n < C.O := C.ny.trans C.yO

theorem plus (t : ℝ) (ha : C.α < t) (hi : t < C.i) : 0 < C.strip.eval t := by
  have hY := hi.trans (C.ik.trans C.kY)
  rw [C.strip_read]
  exact mul_pos (mul_pos (mul_pos (mul_pos (C.lead_pos _ _) (C.lead_pos _ _))
    (mul_pos (sub_pos.mpr (C.ωα.trans ha)) (sub_pos.mpr ha)))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr (hi.trans C.ik))))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hY) (sub_neg.mpr (hY.trans C.Yn)))

theorem minus (t : ℝ) (hi : C.i < t) (hk : t < C.k) : C.strip.eval t < 0 := by
  have ha := C.αρ.trans (C.ρη.trans (C.ηi.trans hi))
  have hY := hk.trans C.kY
  rw [C.strip_read]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos
    (mul_pos (C.lead_pos _ _) (C.lead_pos _ _))
    (mul_pos (sub_pos.mpr (C.ωα.trans ha)) (sub_pos.mpr ha)))
    (mul_neg_of_pos_of_neg (sub_pos.mpr hi) (sub_neg.mpr hk)))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hY) (sub_neg.mpr (hY.trans C.Yn)))

theorem far (t : ℝ) (ht : C.n < t) : 0 < C.strip.eval t := by
  have hy := C.Yn.trans ht
  have hk := C.kY.trans hy
  have hi := C.ik.trans hk
  have ha := C.αρ.trans (C.ρη.trans (C.ηi.trans hi))
  rw [C.strip_read]
  exact mul_pos (mul_pos (mul_pos (mul_pos (C.lead_pos _ _) (C.lead_pos _ _))
    (mul_pos (sub_pos.mpr (C.ωα.trans ha)) (sub_pos.mpr ha)))
    (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hk)))
    (mul_pos (sub_pos.mpr hy) (sub_pos.mpr ht))

theorem nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ (C.sheet false true).eval t := by
  rw [sheet,taylor_eval]
  exact (C.ok.sheet false true).nonneg _ (add_pos ht C.pos).le

end Layout

end
end SPR.N9.Relocate
