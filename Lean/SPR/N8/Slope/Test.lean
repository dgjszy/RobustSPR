import SPR.N8.Slope.Decode
import SPR.N8.Slope.Record

/-!
# Applying the polynomial at the common upper bound
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

namespace Record

variable (R : Record)

theorem nonnegative (hk : R.k ≤ R.cap) :
    0 ≤ total R.h R.t R.n R.x R.w R.cap R.top := by
  let V := R.x/R.t
  let z := (R.n-R.x)/R.x
  let u := R.w/R.cap
  have hp := R.kp.trans_le hk
  have hn := sub_pos.mpr R.xn
  have he : R.x = R.t*V := (mul_div_cancel₀ _ R.tp.ne').symm
  have hb : R.x*z = R.n-R.x := mul_div_cancel₀ _ R.xp.ne'
  have ha : R.x = (2+V)*R.cap := by
    have := R.tp
    have := R.xp
    unfold V cap
    field_simp
  have hw : u*R.x = (2+V)*R.w := by
    calc
      _ = u*((2+V)*R.cap) := by rw [← ha]
      _ = _ := by unfold u; field_simp
  have hl : (1-R.h)*R.x*z ≤ 1 := by
    rw [mul_assoc,hb]
    have h := R.dl
    unfold delta at h
    linarith only [h,mul_nonneg (sub_pos.mpr R.h1).le
      (add_pos (mul_pos zero_lt_two R.xp) (mul_pos R.hp (mul_pos R.np R.xp))).le]
  exact Test.decode R.hp.le R.h1 (div_nonneg R.wp.le hp.le)
    ((div_lt_one hp).mpr (R.wk.trans_le hk)) R.tp.le R.t1 (div_nonneg R.xp.le R.tp.le)
    (div_nonneg hn.le R.xp.le) he (by linarith only [hb]) rfl ha hw R.Hpos R.top_eq hl

end Record

end
end SPR.N8.Slope
