import SPR.N9.SecantPins.Between

/-!
# Relative derivative of the small-to-large comparison between adjacent contacts
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def numeratorRate (t : ℝ) :=
  left C.r t + left C.s t - right C.h t - right C.l t + Middle.slope (E C) t
def squareRate (t : ℝ) :=
  2*(left C.a t + left C.b t - right C.p t - right C.q t)
def speed (t : ℝ) := numeratorRate C t - squareRate C t

theorem width_back {t : ℝ} (ht : 0 < t) (hv : t < C.v) :
    Middle.slope (E C) t - Middle.slope (E C) C.v ≤
      4*(C.v-t)*(1/t)*(1/C.v) := by
  have hw : Middle.slope (E C) C.v ≤ 4/C.v := Interval.cap (source C).good C.zero_v
  have h := mul_le_mul_of_nonneg_left hw (sub_pos.mpr hv).le
  apply le_of_mul_le_mul_left _ ht
  have he : t*(4*(C.v-t)*(1/t)*(1/C.v)) = (C.v-t)*(4/C.v) := by
    field_simp
  rw [he]
  linarith only [h,slope_up C ht hv]

theorem speed_bound {t : ℝ} (ht : t ∈ Ioo C.u C.v) :
    speed C t ≤ (C.v-t) * (left C.r t*left C.r C.v +
      right C.h t*right C.h C.v + right C.l t*right C.l C.v + 7*(1/t)*(1/C.v)) := by
  have h := last C
  change left C.s C.v = 2*left C.a C.v-left C.r C.v+2*left C.b C.v+
    right C.h C.v-2*right C.p C.v+right C.l C.v-2*right C.q C.v-
      Middle.slope (E C) C.v at h
  have he := sub_pos.mpr ht.2
  unfold speed numeratorRate squareRate
  linarith only [h,width_back C (C.zero_u.trans ht.1) ht.2,
    mul_le_mul_of_nonneg_left (between C ht) he.le,
    mul_pos he (mul_pos (right_pos (ht.2.trans (vp C))) (right_pos (vp C))),
    change_l ht.2 (C.ra.trans ((au C).trans ht.1)),change_l ht.2 (C.su.trans ht.1),
    change_l ht.2 ((au C).trans ht.1),change_l ht.2 (C.bs.trans (C.su.trans ht.1)),
    change_r ht.2 (vh C),change_r ht.2 ((vq C).trans C.ql),
    change_r ht.2 (vp C),change_r ht.2 (vq C)]

end
end SPR.N9.SecantPins
