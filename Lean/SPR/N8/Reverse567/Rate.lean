import SPR.N8.Reverse567.Odd
import SPR.N8.Reverse567.Prefix

/-!
# A common comparison of the two early rows with the second weak root
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

/-- Divide W by the sole tail factor that need not be increasing. -/
def Z (B : Frame) (t : ℝ) :=
  (B.h - t) / (B.d - t) * ((B.l - t) / (B.j - t)) * ((B.O - t) / (B.N - t))

def cost (B : Frame) (t : ℝ) :=
  B.g * (B.k - t) * (B.n - t) * (B.d - t) * (B.j - t) /
    ((B.h - t) * (B.l - t) * (B.A - t) * (B.Y - t) * (B.O - t))

theorem Zpos {t : ℝ} (ht : t ≤ B.s) : 0 < B.Z t := by
  unfold Z
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr (ht.trans_lt B.sh))
    (sub_pos.mpr (ht.trans_lt B.sd))) (div_pos (sub_pos.mpr (ht.trans_lt B.sl))
    (sub_pos.mpr (ht.trans_lt B.sj)))) (div_pos (sub_pos.mpr (ht.trans_lt B.sO))
    (sub_pos.mpr (ht.trans_lt B.sN)))

theorem Zmono {t : ℝ} (ht : t < B.s) : B.Z t < B.Z B.s := by
  have hm {x y : ℝ} (hy : B.s < y) (hx : y < x) : (x-t)/(y-t) < (x-B.s)/(y-B.s) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (ht.trans hy)) (sub_pos.mpr hy)]
    linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hx)]
  have h₁ := hm B.sd B.dh
  have h₂ := hm B.sj B.jl
  have h₃ := hm B.sN (B.Nδ.trans B.δO)
  have a := div_pos (sub_pos.mpr (ht.trans B.sh)) (sub_pos.mpr (ht.trans B.sd))
  have b := div_pos (sub_pos.mpr (ht.trans B.sl)) (sub_pos.mpr (ht.trans B.sj))
  have c := div_pos (sub_pos.mpr (ht.trans B.sO)) (sub_pos.mpr (ht.trans B.sN))
  exact mul_lt_mul_of_pos (mul_lt_mul_of_pos h₁ h₂ a (b.trans h₂)) h₃ (mul_pos a b) (c.trans h₃)

theorem atS (B : Frame) : B.W B.s = B.Z B.s * (B.Y - B.s) := by
  unfold W Z
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

include H

set_option maxHeartbeats 800000 in
-- Clear all seven physical denominators in the common odd comparison.
/-- The same gain lower bound must hold at both early rows. -/
theorem Data.pay (hh : B.price B.s < B.G) {t : ℝ} (ht : 0 < t) (he : t < B.η) :
    (B.Y - B.s) * (1 - B.α / B.s) < B.cost t * (B.Y - t - (B.ξ - B.η)) := by
  have hts := he.trans (B.ηξ.trans B.ξs)
  have hp := mul_pos (sub_pos.mpr B.sY) (sub_pos.mpr (div_lt_one B.sp |>.mpr B.αs))
  have hr := mul_lt_mul_of_pos_right (Zmono hts) hp
  rw [price,atS,mul_assoc] at hh
  have hs := hr.trans hh
  have hd := sub_pos.mpr (hts.trans B.sd)
  have hj := sub_pos.mpr (hts.trans B.sj)
  have hN := sub_pos.mpr (hts.trans B.sN)
  have hY := sub_pos.mpr (hts.trans B.sY)
  have hA := sub_pos.mpr (hts.trans B.sA)
  have hl := sub_pos.mpr (hts.trans B.sl)
  have hO := sub_pos.mpr (hts.trans B.sO)
  have hH := sub_pos.mpr (hts.trans B.sh)
  apply lt_of_mul_lt_mul_left _ (Zpos hts.le).le
  apply hs.trans
  have ho := H.oddLoss ht he
  unfold cost Z
  field_simp
  linarith only [ho]

end Frame

end
end SPR.N8.Reverse567
