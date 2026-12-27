import SPR.N9.CrossedMean.Linear

/-!
# Upper supports of the earlier width from one jet

An arbitrary affine majorant on the allowed exponents is sufficient.
Between zero and four the chord between the extreme powers works in
the direct chart. The reverse chart uses the shorter chord from one.
-/
namespace SPR.N9.CrossedMean
noncomputable section
open Polynomial SPR.N8

variable {W : ℝ[X]} {t v a b : ℝ}

theorem majorant (hw : Middle.Width W) (hv : 0 < v)
    (h : ∀ i : ℕ, i ≤ 4 → 0 < W.coeff i → t ^ i ≤ v ^ i * (a + i * b)) :
    W.eval t ≤ action W a (b * v) v := by
  rw [decompose hw.degree hv, eval_eq_sum_range' (show W.natDegree < 5 from
    Nat.lt_succ_of_le hw.degree)]
  apply Finset.sum_le_sum
  intro i hi
  rcases (hw.coeff i).eq_or_lt with he|hp
  · simp [← he]
  rw [term,← mul_assoc (i : ℝ) b v, mul_div_cancel_right₀ _ hv.ne']
  exact mul_le_mul_of_nonneg_left (h i (by rw [Finset.mem_range] at hi; omega) hp) hp.le

def left (rev : Bool) (r : ℝ) := if rev then (4 * r - r ^ 4) / 3 else 1

def tilt (rev : Bool) (r : ℝ) := if rev then (r ^ 4 - r) / 3 else (r ^ 4 - 1) / 4

theorem direct {r : ℝ} (hr : 0 ≤ r) (i : ℕ) (hi : i ≤ 4) :
    r ^ i ≤ left false r + i * tilt false r := by
  have hp := sq_nonneg (r - 1)
  have hq := mul_nonneg hr hp
  have hs := mul_nonneg (sq_nonneg r) hp
  interval_cases i <;> norm_num [left, tilt] <;> linarith only [hp, hq, hs]

theorem reverse {r : ℝ} (hr : 0 ≤ r) (i : ℕ) (hi : i ≤ 4) (hl : 0 < i) :
    r ^ i ≤ left true r + i * tilt true r := by
  have hp := sq_nonneg (r - 1)
  have hq := mul_nonneg hr hp
  have hs := mul_nonneg (sq_nonneg r) hp
  interval_cases i <;> norm_num [left, tilt] <;> linarith only [hq, hs]

theorem chord (ht : 0 ≤ t) (hv : 0 < v) (rev : Bool) (i : ℕ) (hi : i ≤ 4)
    (hr : rev = true → 0 < i) :
    t ^ i ≤ v ^ i * (left rev (t / v) + i * tilt rev (t / v)) := by
  rw [mul_comm,← div_le_iff₀ (pow_pos hv i),← div_pow]
  cases rev
  · exact direct (div_nonneg ht hv.le) i hi
  exact reverse (div_nonneg ht hv.le) i hi (hr rfl)

end
end SPR.N9.CrossedMean
