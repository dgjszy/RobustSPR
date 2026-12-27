import SPR.N8.Radius.Constant
import SPR.N8.Radius.Scale

/-!
# Removing the physical time scale in the constant coefficient comparison
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

theorem normalized {g n : ℝ} (D : Payments P.toFrame g n) (B : Budget P) :
    54 * P.p₀ ^ 2 * P.ℓ <
    20 * (P.A - 1) ^ 3 * P.p₀ * (P.A * (g / P.t) + 3 * (P.A - 1)) * P.V 4 := by
  have hh := raw P D.small B
  have hp := zero_lt_one.trans P.p₀p
  have ht := P.pos
  have ha := zero_lt_one.trans P.Ap
  have hl := P.ℓp
  have hw : 2*27*P.t^2*(P.t-P.y)^4 <
      20*P.y^3*(g+3*P.y)*(P.t-P.h)*(P.l-P.t)*P.V 4 := by
    linarith only [hh,mul_le_mul_of_nonneg_right D.width
      (mul_pos (mul_pos (sub_pos.mpr P.ht) (sub_pos.mpr P.tl)) B.positive).le]
  have := sub_pos.mpr P.yt
  have := sub_pos.mpr P.ht
  have := sub_pos.mpr P.tl
  have hy : P.t-P.y = P.t/P.A := by
    unfold A; field_simp
  have hy' : P.y = P.t*(P.A-1)/P.A := by
    rw [eq_div_iff ha.ne']
    linarith only [(eq_div_iff ha.ne').mp hy]
  have hx : P.t-P.h = P.t/P.p₀ := by
    unfold p₀; field_simp
  have he : P.l-P.t = P.t/P.ℓ := by
    unfold ℓ; field_simp
  rw [hy,hx,he,hy'] at hw
  field_simp at hw ⊢
  linarith only [hw,mul_lt_mul_of_pos_left hw hp]

end
end SPR.N8.Radius
