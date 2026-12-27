import Mathlib.Tactic

/-!
# Upper bounds for all ordinary width monomials at the first mark
-/

namespace SPR.N9.Bend

noncomputable section


variable {t y n g p : ℝ}

theorem falling {k : ℕ} (hn : 0 < n) (_hy : 0 < y) (ht : n * y < 1) (hg : k * n ≤ g) :
    (1 + g * y) * (1 - n * y) ^ k ≤ 1 + (g - k * n) * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hg ⊢
    have h := mul_le_mul_of_nonneg_right (ih (by linarith only [hg,hn])) (sub_pos.mpr ht).le
    have h₀ : 0 ≤ g - k * n := by linarith only [hg,hn]
    rw [pow_succ,← mul_assoc]
    linarith only [h,mul_nonneg (mul_nonneg h₀ hn.le) (sq_nonneg y)]

theorem root_zero (ht : 0 < t) (ht' : 3 * t ≤ 1) (i : ℕ) (hi : i ≤ 4) :
    (1 + 2 * t) * (1 - t) ^ i ≤ 1 + (2 - i) * t := by
  have h₀ : 0 ≤ 2 - 8 * t + 7 * t ^ 2 - 2 * t ^ 3 := by
    have he : 0 ≤ 2 - 8 * t + (19 / 3) * t ^ 2 := by
      linarith only [ht',sq_nonneg (t - 1 / 3)]
    linarith only [he,mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg t)]
  interval_cases i <;> norm_num <;>
    linarith only [sq_nonneg t,pow_pos ht 4,mul_nonneg h₀ (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht' (sq_nonneg t)]

theorem odd_back (hn : 0 < n) (hy : 0 < y) (ht : 3 * (n * y) ≤ 1)
    (hg : 2 * n ≤ g) (i : ℕ) (hi : i ≤ 4) :
    (1 + g * y) * (1 - n * y) ^ i ≤ 1 + (g - i * n) * y := by
  have ht' : 0 ≤ 1 - n * y := by linarith only [ht]
  have hu := pow_le_one₀ ht' (sub_le_self _ (mul_pos hn hy).le) (n := i)
  linarith only [root_zero (mul_pos hn hy) ht i hi,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) hy.le) (sub_nonneg.mpr hu)]

theorem initial (hn : 0 < n) (hn' : n ≤ 1 / 2) (hy : 0 < y)
    (k : ℕ) (hk : k ≤ 3) :
    (1 - n * y) ^ k ≤ 1 - k * n * y + k * n * y ^ 2 := by
  interval_cases k <;> norm_num <;>
    linarith only [mul_nonneg (sub_nonneg.mpr hn') (mul_pos hn (pow_pos hy 2)).le,
      mul_pos hn (pow_pos hy 2),pow_pos (mul_pos hn hy) 3]

theorem even_back (hn : 0 < n) (hn' : n ≤ 1 / 2) (hy : 0 < y) (ht : n * y < 1)
    (hg : 0 < g) (hp : 0 < p) (hp' : p * y < 1) (k : ℕ) (hk : k ≤ 3) :
    (1 - p * y) * ((1 + g * y) * (1 - n * y) ^ k) ≤
    1 + (g - p - k * n) * y + (p + 1) * max 0 (k * n - g) * y ^ 2 := by
  rcases le_or_gt (k * n : ℝ) g with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have ha := mul_le_mul_of_nonneg_left (falling hn hy ht h) (sub_pos.mpr hp').le
    linarith only [ha,mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr h)) (sq_nonneg y)]
  rw [max_eq_right (sub_pos.mpr h).le]
  have hi := mul_le_mul_of_nonneg_left (initial hn hn' hy k hk) (sub_pos.mpr h).le
  have hj := mul_le_mul_of_nonneg_left
    (falling hn hy ht (le_refl (k * n : ℝ))) hg.le
  have h₀ : (1 + g * y) * (1 - n * y) ^ k ≤ 1 + (g - k * n) * y + (k * n - g) * y ^ 2 := by
    apply le_of_mul_le_mul_left _ (hg.trans h)
    linarith only [hi,hj]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_pos.mpr hp').le,
    mul_pos (mul_pos hp (sub_pos.mpr h)) (pow_pos hy 3)]

end
end SPR.N9.Bend

