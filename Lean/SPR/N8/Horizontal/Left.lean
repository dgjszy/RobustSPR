import SPR.N8.Horizontal.Discount
import SPR.N8.Horizontal.Cross

/-!
# The left window before optimizing the reading point

Only the height h is needed in the quotient. It is strictly between
w² and w, so both weight and contact location can later use convexity.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

def x := F.s/F.k

theorem xp : 0 < F.x := div_pos F.sp F.kp

theorem left_bound {l : ℝ} (hl : 0 ≤ l) (ht : l < 1) :
    (1 + F.I * (F.x * l)) * (1 + F.P * F.x) * (1 + F.L * (F.x * l)) * (1 + F.R * F.x)*
      (1 - l) * (1 - F.a) * (F.k + l) * (F.k + F.r) * (1 + F.x * l) ^ 2 <
      ((1 - F.a * l) * (1 - F.η * l)) ^ 2 * (F.k + F.h * l) ^ 2 * (1 + F.x) ^ 4 := by
  have hk := F.kp
  have he := F.first (l/F.k) (by positivity) (by rw [mul_div_cancel₀ _ hk.ne']; exact ht)
  have h₁ : (1-F.u*l)^2*(1-F.v*l)^2 ≤ ((1-F.a*l)*(1-F.η*l))^2 := by
    rcases hl.eq_or_lt with h|h
    · simp [← h]
    exact product_less h ht.le F.vt (F.ua.trans F.av) F.sum F.center
  have he' : F.toFrame.pair 1 (l/F.k) ≤ ((1-F.a*l)*(1-F.η*l))^2 := by
    unfold Frame.pair
    rw [mul_assoc, mul_div_cancel₀ _ hk.ne',mul_assoc F.v,mul_div_cancel₀ _ hk.ne']
    exact h₁
  unfold Frame.ceiling at he
  have hb := he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (sq_nonneg _)) (sq_nonneg _)) (by positivity))
  have hs := F.sp
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (1+F.s*(l/F.k)))
  unfold Frame.left Frame.right at hb
  unfold x
  rw [mul_div_cancel₀ _ hk.ne',mul_assoc F.a,mul_div_cancel₀ _ hk.ne'] at hb
  convert mul_lt_mul_of_pos_left hb (sq_pos_of_pos hk) using 1
  all_goals field_simp

end Scale

end
end SPR.N8.Horizontal
