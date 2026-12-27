import SPR.N8.Fourth.Gain

/-!
# The growth test as a single positive-part inequality
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

namespace Window

variable (F : Window)

theorem total : F.D * (F.κ - F.R) ≤ F.R * F.A - F.κ * F.P := by
  have he : F.κ ≤ F.R*((F.D+F.A)/(F.D+F.P)) := F.grow
  rw [← mul_div_assoc,le_div_iff₀ (add_pos F.dp F.pp)] at he
  linarith only [he]

theorem growth : F.D * (F.k - F.R) * F.r < (F.R * F.r - F.t) * F.A := by
  have he := mul_lt_mul_of_pos_left
    (sub_lt_sub_right F.kp' F.R) F.dp
  have hr := mul_lt_mul_of_pos_right (he.trans_le F.total) F.rp
  linarith only [hr,F.angle]

theorem large : F.t < F.R * F.r := by
  rcases le_or_gt F.κ F.R with he|he
  · exact F.strict.trans_le (mul_le_mul_of_nonneg_right he F.rp.le)
  have ht := mul_pos F.dp (sub_pos.mpr he)
  have h₁ := mul_lt_mul_of_pos_right (ht.trans_le F.total) F.rp
  apply lt_of_mul_lt_mul_left _ F.ap.le
  linarith only [h₁,F.angle]

theorem upper : (F.r - 2 * F.t / F.k) * F.A ≤ F.r := by
  have h₁ : F.r*F.P ≤ F.t*F.A/F.k := by
    rw [le_div_iff₀ F.kp]
    have h₂ := mul_le_mul_of_nonneg_right F.kp'.le (mul_pos F.rp F.pp).le
    linarith only [h₂,F.angle]
  have h₃ := mul_lt_mul_of_pos_left F.small_angle F.rp
  linear_combination h₃+2*h₁

theorem growth_test :
    F.t + max 0 (F.k - F.R) * F.D * max 0 (F.r - 2 * F.t / F.k) < F.R * F.r := by
  rcases le_or_gt F.k F.R with hk|hk
  · rw [max_eq_left (sub_nonpos.mpr hk),zero_mul,zero_mul,add_zero]
    exact F.large
  rcases le_or_gt F.r (2*F.t/F.k) with ht|ht
  · rw [max_eq_left (sub_nonpos.mpr ht),mul_zero,add_zero]
    exact F.large
  rw [max_eq_right (sub_nonneg.mpr hk.le),max_eq_right (sub_nonneg.mpr ht.le)]
  have h := mul_le_mul_of_nonneg_left F.upper (mul_pos F.dp (sub_pos.mpr hk)).le
  apply lt_of_mul_lt_mul_right _ F.ap.le
  linarith only [h,F.growth]

end Window

end
end SPR.N8.Fourth
