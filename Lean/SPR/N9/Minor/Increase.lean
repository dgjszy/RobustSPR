import SPR.N9.Minor.Initial
import SPR.N9.Minor.Identity

/-!
# The two early contacts force the opposite sign
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

open SPR.N8.Fourth (Rate)

def strength := (0 + (L.slope + SPR.N8.Middle.slope L.E L.b)) -
  (1 / L.b + 2 * (-(1 / (L.g - L.b)) + -(1 / (L.w - L.b)) + -(1 / (L.q - L.b))))

theorem rate_Y : Rate L.b L.Y L.strength := by
  have hg := L.bu.trans (L.uf.trans L.fg)
  have hw := hg.trans L.gw
  have hq := hw.trans L.wq
  have ht := ((Quartet.down hg).mul (Quartet.down hw)).mul (Quartet.down hq)
  exact Quartet.divide ((Rate.constant L.amp).mul L.Qrate)
    ((Quartet.unit L.bp).mul ht.square) (mul_pos L.bp (L.tail_pos hg))

theorem strength_pos : -(1 + 1 / L.site.F) < L.strength := by
  have hg := L.bu.trans (L.uf.trans L.fg)
  have hq := hg.trans (L.gw.trans L.wq)
  have h := L.amount
  rw [L.bv,add_sub_cancel_left,div_one,← L.Feq,
    show 2 / (L.w - L.b) = 2 * (1 / (L.w - L.b)) by ring] at h
  unfold strength
  linarith only [h,L.even.slope_nonneg L.bp,one_div_pos.mpr (sub_pos.mpr hg),
    one_div_pos.mpr (sub_pos.mpr hq)]

theorem increase : 0 < (L.site.F + 1) * L.Y L.b + L.site.F * deriv L.Y L.b := by
  have hp := L.bu.trans (L.uf.trans L.fg)
  have hy : 0 < L.Y L.b := div_pos (mul_pos L.amp_pos L.Qb) (mul_pos L.bp (L.tail_pos hp))
  have hn := mul_lt_mul_of_pos_left L.strength_pos L.site.Fp
  rw [mul_neg,mul_add,mul_one,mul_one_div,div_self L.site.Fp.ne'] at hn
  have hd := L.rate_Y
  unfold Rate at hd
  rw [hd.deriv]
  linarith only [mul_lt_mul_of_pos_right hn hy]
end Frame

end
end SPR.N9.Minor

