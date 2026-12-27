import SPR.N9.Slant.Decode
import SPR.N9.Slant.Bounds

/-!
# Applying the bound in unscaled coordinates
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

namespace Record

variable (R : Record)

theorem nonnegative (hk : R.k ≤ R.cap) :
    0 ≤ total R.h R.t R.n R.x R.w R.cap R.top := by
  let V := R.x / R.t
  let z := (R.n - R.x) / R.x
  let u := R.w / R.cap
  have hp := R.kp.trans_le hk
  have hn := sub_pos.mpr R.xn
  have he : R.x = R.t * V := (mul_div_cancel₀ _ R.tp.ne').symm
  have hb : R.x * z = R.n - R.x := mul_div_cancel₀ _ R.xp.ne'
  have ha : R.x = (2 + V) * R.cap := by
    have := R.tp
    have := R.xp
    unfold V cap
    field_simp
  have hw : u * R.x = (2 + V) * R.w := by
    calc
      _ = u * ((2 + V) * R.cap) := by rw [← ha]
      _ = _ := by unfold u; field_simp
  have hl : (1 - R.h) * (1 - R.t) * R.x * z ≤ 1 := by
    rw [mul_assoc,hb]
    exact R.correction
  have hd : u * V = (2 + V) * R.b := by
    apply mul_right_cancel₀ R.tp.ne'
    rw [mul_assoc,show V * R.t = R.x by rw [mul_comm,← he],hw,b,mul_assoc,
      div_mul_cancel₀ _ R.tp.ne']
  exact Test.decode R.hp.le R.h1 (div_nonneg R.wp.le hp.le)
    ((div_lt_one hp).mpr (R.wk.trans_le hk)) R.tp.le R.t1 (div_nonneg R.xp.le R.tp.le)
    (div_nonneg hn.le R.xp.le) he (by linarith only [hb]) rfl ha hw hd R.Hpos R.top_eq hl

end Record

end
end SPR.N9.Slant

