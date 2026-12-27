import SPR.N9.Rebate.Offset

/-!
# One normalized upper estimate after restoring the low position
-/
namespace SPR.N9.Rebate
noncomputable section

variable {B H D C δ β J s b t X : ℝ}

theorem tilt_form (hs : 0 < s) :
    tilt B H D (1 / s) C δ β =
      (1 - H) * (D - B) *
        ((s * ((C - 1 / s) / (C - H)) +
          s * (extra B H (1 / s) C δ β / (C - H))) / (1 - B * s)) := by
  have he : 1 / s - B = (1 - B * s) / s := by field_simp
  unfold tilt
  rw [he,div_div_eq_mul_div]
  ring

theorem discount (hd : 0 < δ) (he : δ < β) (hj : β / δ < J)
    (hp : 0 < H) (hb : H < B) (hu : B < D) (hd' : D < 1)
    (ha : 0 < b) (hl : b < s) (hs : s < t) (ht : t < 1) (hc : 1 / s < C)
    (h : 1 - D < tilt B H D (1 / s) C δ β)
    (hc' : (C - 1 / s) / (C - H) < X) :
    1 - D < (1 - H) * (D - B) *
      ((t * X + (1 - 1 / J) * (1 / H - b)) / (1 - B * t)) := by
  have bs := ha.trans hl
  have b1 := hu.trans hd'
  have hq := b1.trans ((one_lt_div bs).mpr (hs.trans ht))
  have hj' := (one_lt_div hd).mpr he
  have hθ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans (hj'.trans hj))).mpr (hj'.trans hj))
  have hxp := (div_pos (sub_pos.mpr hc) (sub_pos.mpr ((hb.trans hq).trans hc))).trans hc'
  have hpay := mul_lt_mul_of_pos_left (paid hd he hj hp hb hq hc) bs
  have hw : s * ((1 - 1 / J) * ((1 / s - H) / H)) = (1 - 1 / J) * (1 / H - s) := by
    have := zero_lt_one.trans (hj'.trans hj)
    field_simp
  rw [hw] at hpay
  rw [tilt_form bs] at h
  refine h.trans_le (mul_le_mul_of_nonneg_left ?_
    (mul_pos (sub_pos.mpr (hb.trans b1)) (sub_pos.mpr hu)).le)
  have he' := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_right b1.le (bs.trans hs).le ht)
  refine div_le_div₀ (add_pos (mul_pos (bs.trans hs) hxp)
    (mul_pos hθ (sub_pos.mpr ((hl.trans (hs.trans ht)).trans
      ((one_lt_div hp).mpr (hb.trans b1)))))).le ?_ he'
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.le (hp.trans hb).le) _)
  exact add_le_add ((mul_lt_mul_of_pos_left hc' bs).trans
    (mul_lt_mul_of_pos_right hs hxp)).le
    (hpay.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left hl _) hθ)).le

end
end SPR.N9.Rebate
