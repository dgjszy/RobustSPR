import SPR.N9.RatioCost.Shift

/-!
# The high cost drops after a common change of units
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Shift
variable (S : Shift)

open Floor.Source (rate rate_eq)

theorem pos {x : ℝ} (h : S.Z < x) : 0 < S.Y x := div_pos (sub_pos.mpr h) S.wp
theorem large {x : ℝ} (h : 1 < x) : x < S.Y x := by
  rw [Y,lt_div_iff₀ S.wp,w]
  linarith only [mul_pos S.zp (sub_pos.mpr h)]
theorem small {x : ℝ} (h : x < 1) : S.Y x < x := by
  rw [Y,div_lt_iff₀ S.wp,w]
  linarith only [mul_pos S.zp (sub_pos.mpr h)]

theorem rate_lt {X E : ℝ} (h : 1 < X) (he : X < E) :
    rate (S.Y X) (S.Y E) < rate X E := by
  have hp := one_pos.trans (h.trans he)
  have hz := sub_pos.mpr (S.z1.trans (h.trans he))
  have hw := S.wp
  rw [rate_eq _ _ (hp.trans (S.large (h.trans he))),rate_eq _ _ hp,sub_lt_sub_iff_left,
    S.above,S.diff,Y,div_div_div_cancel_right₀ hw.ne',div_div_div_cancel_right₀ hw.ne']
  have hh := sub_lt_self E S.zp
  exact mul_lt_mul (div_lt_div_of_pos_left (sub_pos.mpr (h.trans he)) hz hh)
    (div_lt_div_of_pos_left (sub_pos.mpr he) hz hh).le
    (div_pos (sub_pos.mpr he) hp) (div_pos (sub_pos.mpr (h.trans he)) hz).le

theorem inv {B X E : ℝ} (hb : S.Z < B) (hb' : B < 1) (hx : 1 < X) (he : X < E)
    (h : 1 / X - 1 / E < 1 / B - 1) :
    1 / S.Y X - 1 / S.Y E < 1 / S.Y B - 1 := by
  have hp := one_pos.trans hx
  have hq := hp.trans he
  have ha := S.large hx
  have hc := S.large (hx.trans he)
  have h₁ := hp.trans ha
  have h₂ := hq.trans hc
  have h₃ := S.pos hb
  have h₄ := S.zp.trans hb
  have hw := S.wp
  have ht : (E - X) * S.Y B < (1 - B) * (S.Y X * S.Y E) := by
    field_simp at h
    have hl := mul_lt_mul_of_pos_left (S.small hb') (sub_pos.mpr he)
    have hr := mul_le_mul_of_nonneg_left (mul_le_mul ha.le hc.le hq.le h₁.le) (sub_pos.mpr hb').le
    linarith only [h,hl,hr]
  have hu : (S.Y E - S.Y X) * S.Y B < (1 - S.Y B) * (S.Y X * S.Y E) := by
    rw [S.diff,S.below]
    field_simp
    simpa only [mul_assoc] using ht
  field_simp
  linarith only [hu]

end Shift

end
end SPR.N9.RatioCost
