import SPR.N8.Vertical.Envelope
import SPR.N8.Horizontal.Cross

/-!
# The left window before optimizing the reading point

The late affine bound can use either the scale s or the upper contact h.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame product_less)
open Projection

namespace Scale

variable (F : Scale)

theorem left_bound {N : ℝ} (hn : F.s * F.C.n ≤ N) (hg : F.C.N ≤ N)
    {l : ℝ} (hl : 0 ≤ l) (ht : l < 1) :
    (1 + F.I * (F.x * l)) * (1 + F.P * F.x) * (1 + F.O * (F.x * l))*
      (1 - l) * (1 - F.a) * (F.k + l) * (F.k + F.r) * (1 + F.x * l) ^ 4 <
      ((1 - F.a * l) * (1 - F.η * l)) ^ 2 * (F.k + N * l) ^ 2 * (1 + F.x) ^ 3 *
        (1 + F.C.e * (F.x * l)) ^ 2 := by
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
  have hs := F.sp
  replace he := he.trans_le (mul_le_mul_of_nonneg_right
    (F.major hn hg zero_le_one (by positivity)) (by positivity))
  have hb := he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (sq_nonneg _)) (sq_nonneg _)) (by positivity))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+F.s/F.k by positivity)
  unfold weak actual at hb
  unfold x
  rw [mul_div_cancel₀ _ hk.ne',mul_assoc F.a,mul_div_cancel₀ _ hk.ne'] at hb
  convert mul_lt_mul_of_pos_left hb (sq_pos_of_pos hk) using 1
  all_goals field_simp

end Scale

end
end SPR.N8.Vertical

