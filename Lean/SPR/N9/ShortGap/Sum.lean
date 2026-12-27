import SPR.N9.ShortGap.Trial

/-!
# A monotone sum of the two physical inverse distances
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8.Stack

def secondRate (a t : ℝ) := 1 - 1 / (1 + t * (1 / a - 1))

variable {a t x : ℝ}

theorem second (ha : 0 < a) (ht : 0 ≤ t) (hu : a < 1) :
    secondRate a t = t * (1 - a) / (a + t * (1 - a)) := by
  have hh := sub_pos.mpr hu
  have hp := sub_pos.mpr ((one_lt_div ha).mpr hu)
  rw [secondRate]
  field_simp
  ring

theorem sum_mono (ha : 0 < a) (hx : a ≤ x) (hu : x < 1) (ht : 0 ≤ t) (hk : t ≤ 1)
    (hb : secondRate a t < a) :
    a + secondRate a t ≤ x + secondRate x t := by
  have hi := hx.trans_lt hu
  have hd := ha.trans_le hx
  have hm := sub_pos.mpr hi
  have hn := sub_pos.mpr hu
  rw [second ha ht hi] at hb ⊢
  rw [second hd ht hu]
  rw [div_lt_iff₀ (by positivity)] at hb
  have hc : 0 < a * x - t * (1 - a) * (1 - x) := by
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hx) ha.le,
      mul_nonneg (sub_nonneg.mpr hx) (mul_nonneg ht hm.le)]
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr hk)) hc.le]

theorem together {F : Scale} (h : Trial F) (hx : F.a ≤ x) (hu : x < 1) :
    F.a + F.b ≤ x + secondRate x (F.s * F.k ^ 2) := by
  have ht := sq_pos_of_pos F.kp
  have hk := pow_le_one₀ F.kp.le F.kt.le (n := 2)
  have he : F.b = secondRate F.a (F.s * F.k ^ 2) := by
    rw [Scale.b,Scale.q,Scale.R,Scale.V,secondRate,mul_assoc]
  rw [he]
  exact sum_mono F.ap hx hu (mul_pos F.sp ht).le
    ((mul_le_of_le_one_right F.sp.le hk).trans F.st.le) (he ▸ h.ba)
end
end SPR.N9.ShortGap

