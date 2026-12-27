import SPR.N9.Slant.Record

/-!
# The upper bound and the one correction paid by the constant term
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

namespace Record

variable (R : Record)


theorem ht : 0 < 1 - R.h * R.t :=
  sub_pos.mpr ((mul_lt_mul_of_pos_right R.h1 R.tp).trans
    (by simpa only [one_mul] using R.t1 : 1 * R.t < 1))

theorem Hpos : 0 < R.den := by
  have hg : 1 ≤ coeff R.h R.t := by
    unfold coeff
    linarith only [sq_nonneg (1 - R.h * R.t),R.ht]
  have hf : 0 < priceD R.h R.t := by
    unfold priceD
    linarith only [sq_nonneg (1 - R.h * R.t),R.ht]
  have hh := R.ht
  have hp := zero_lt_one.trans_le hg
  have hz : 0 < 3 * coeff R.h R.t - 1 := by linarith
  have hb := div_pos R.wp R.tp
  have hw := R.fp
  have hx := R.tp
  unfold den H H₂ H₃ b
  positivity

theorem top_eq : H R.h R.t R.b R.f * R.top = L R.h R.t R.b R.f R.n R.x R.w :=
  mul_div_cancel₀ R.num R.Hpos.ne'

theorem le_top : R.D ≤ R.top := by
  rw [top,le_div_iff₀ R.Hpos,den,num,H,L,b]
  linarith only [R.second,mul_le_mul_of_nonneg_left R.third R.fp]

theorem correction : (1 - R.h) * (1 - R.t) * (R.n - R.x) ≤ 1 := by
  have ha := sub_pos.mpr R.h1
  have hb := sub_pos.mpr R.t1
  have hc : (1 - R.h * R.t) * (1 - R.h) * (R.n - R.x) ≤ 1 + R.t - R.h * R.t := by
    have h := R.dl
    unfold delta at h
    linarith only [h,mul_nonneg (mul_pos R.ht ha).le
      (add_pos (mul_pos zero_lt_two R.xp) (mul_pos R.hp (mul_pos R.np R.xp))).le]
  apply le_of_mul_le_mul_left _ R.ht
  linarith only [mul_le_mul_of_nonneg_left hc hb.le,mul_nonneg ha.le (sq_nonneg R.t)]

end Record

end
end SPR.N9.Slant

