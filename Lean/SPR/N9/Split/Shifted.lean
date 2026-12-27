import SPR.N9.Split.Bounds

/-!
# One inequality for the two shifted terms without a zero constant hypothesis
-/

namespace SPR.N9.Split

noncomputable section

namespace Scale

variable (S : Scale)

def χ := (S.x - S.y) / (1 - S.y)
def price (t : ℝ) :=
  S.p * (1 - S.L.r*t) * (1 - S.L.s*t) / ((1 - S.L.a*t) * (1-t))
def bonus (t : ℝ) :=
  (1 - S.χ * (S.L.s * (1-t) / (1 - S.L.s*t))) / 2

theorem χp : 0 < S.χ := div_pos (sub_pos.mpr S.yx) (sub_pos.mpr S.yu)
theorem χu : S.χ < 1 :=
  (div_lt_one (sub_pos.mpr S.yu)).mpr (sub_lt_sub_right S.lt _)

namespace Positive

variable {S} (h : S.Positive)
include h

theorem small : S.p * S.L.s < 1 :=
  lt_trans (mul_lt_mul_of_pos_left (by linarith only [S.L.ar] :
    S.L.s < S.L.r + S.L.s - S.L.a) S.gain) h.price

theorem shift {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    1 + (S.p - 1)/(1-t) ≤ S.price t := by
  have ha : 0 < 1 - S.L.a*t := by
    have := mul_le_of_le_one_right S.L.nonneg hu.le
    linarith only [this,S.L.small]
  have hb := sub_pos.mpr hu
  rw [Scale.price,le_div_iff₀ (mul_pos ha hb)]
  have he := mul_nonneg ht (sub_nonneg.mpr h.price.le)
  have hh := mul_nonneg (sq_nonneg t) h.zero
  unfold e₀ at hh
  rw [show (1 + (S.p-1)/(1-t)) * ((1-S.L.a*t)*(1-t)) =
    (1-S.L.a*t)*(S.p-t) by field_simp; ring]
  linarith only [he,hh]

theorem bonus_bound {t : ℝ} (hu : t < 1) :
    (1 - S.χ / (1 + (S.p-1)/(1-t)))/2 < S.bonus t := by
  have ha : 0 < 1 - S.L.s*t := by
    have := mul_le_of_le_one_right S.L.sp.le hu.le
    linarith only [this,S.L.lt]
  have hb := sub_pos.mpr hu
  have hc := add_pos zero_lt_one (div_pos (sub_pos.mpr h.p1) hb)
  have hi : S.L.s * (1-t) / (1-S.L.s*t) < 1 / (1 + (S.p-1)/(1-t)) := by
    rw [div_lt_div_iff₀ ha hc,one_mul]
    rw [show S.L.s * (1-t) * (1 + (S.p-1)/(1-t)) = S.L.s*(S.p-t) by field_simp; ring]
    linarith only [h.small]
  have hh := mul_lt_mul_of_pos_left hi S.χp
  rw [mul_one_div] at hh
  unfold bonus
  linarith only [hh]

end Positive
end Scale
end
end SPR.N9.Split

