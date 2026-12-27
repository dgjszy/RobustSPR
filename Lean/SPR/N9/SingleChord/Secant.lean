import SPR.N9.SingleScale.Domain
import SPR.N9.Pole44.Board

/-!
# Retain the d, h pair in the first chord and the fourth - contact price
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout

variable (t : Layout)

/-- In ordinary distances this is 1 / d - 1 / h. -/
def loss := t.D - t.X + t.X * t.H

theorem loss_eq : t.loss = 1 / t.d - 1 / t.h := by
  have hx := t.xp
  have hh := t.hp
  rw [loss, H, X, D]
  field_simp
  ring

theorem loss_pos : 0 < t.loss :=
  add_pos (sub_pos.mpr t.XD) (mul_pos t.Xp t.Hp)

def amplification (y : ℝ) := 1 + (y - t.a) * t.loss / (1 - y * t.X)
def margin (y : ℝ) :=
  (t.s - y) / (t.s - t.a) * ((y - t.r) / (t.a - t.r) * (t.a / y) * t.amplification y)

def actual (y : ℝ) := (t.s - y) / (t.s - t.a) *
  ((y - t.r) / (t.a - t.r) * (t.a / y) * ((t.h - y) / (t.h - t.a)) * ((t.d - t.a) / (t.d - y)))

theorem amplify {y : ℝ} (hy : t.a < y) (hu : y ≤ 1) :
    t.amplification y ≤ (t.h - y) / (t.h - t.a) * ((t.d - t.a) / (t.d - y)) := by
  have hd := sub_pos.mpr (hu.trans_lt t.dp)
  have ha := sub_pos.mpr (hy.trans_le hu |>.trans (t.xw.trans t.xh))
  have hz := sub_pos.mpr (t.dx.trans t.xh)
  have hp := one_pos.trans t.dp
  have hh := t.hp
  have hx := t.xp
  have hm := t.ap.trans hy
  have hf := t.xw
  have he : 0 < 1 - y * t.X := by
    rw [X,mul_one_div]
    exact sub_pos.mpr ((div_lt_one hx).mpr (hu.trans_lt hf))
  have hr : t.loss ≤ (1 - y * t.X) * ((t.h - t.d) / ((t.h - t.a) * (t.d - y))) := by
    have hg : t.d - y ≤ t.d * (1 - y * t.X) := by
      rw [X]
      field_simp
      linarith only [mul_pos hm (sub_pos.mpr t.dx)]
    have hs := mul_le_mul (sub_le_self t.h t.ap.le) hg hd.le hh.le
    rw [loss_eq]
    field_simp
    linarith only [hs]
  rw [amplification, ← le_sub_iff_add_le', div_le_iff₀ he]
  have hv : (t.h - y) / (t.h - t.a) * ((t.d - t.a) / (t.d - y)) - 1 =
      (y - t.a) * ((t.h - t.d) / ((t.h - t.a) * (t.d - y))) := by
    field_simp
    ring
  rw [hv]
  linarith only [mul_le_mul_of_nonneg_left hr (sub_pos.mpr hy).le]

theorem compare {y : ℝ} (hy : t.a < y) (hu : y ≤ 1) :
    t.margin y ≤ t.actual y := by
  have ha := t.ap.trans hy
  have hr := t.ra.trans hy
  have hp := mul_pos (div_pos (sub_pos.mpr hr) (sub_pos.mpr t.ra)) (div_pos t.ap ha)
  have hf := hu.trans_lt t.ws
  have hs := div_pos (sub_pos.mpr hf) (sub_pos.mpr (hy.trans hf))
  rw [margin,actual, mul_assoc _ ((t.h - y) / (t.h - t.a))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (t.amplify hy hu) hp.le) hs.le

end SPR.N9.SingleScale.Layout
end
