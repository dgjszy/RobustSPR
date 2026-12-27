import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Adjacent powers as simultaneous lower supports

The argument works for all degrees. The difference of the supports
at consecutive indices has a square factor. Consequently the best
index is independent of the positive evaluation ratio.
-/
namespace SPR.N9.Adjacent
noncomputable section

/-- Value y and logarithmic-coordinate derivative d at ratio one. -/
def cost (r y d : ℝ) (p : ℕ) := r^p * (y + (r-1)*(d-p*y))

theorem step (r y d : ℝ) (p : ℕ) :
    cost r y d (p+1) - cost r y d p = r^p*(r-1)^2*(d-(p + 1 : ℕ) * y) := by
  simp only [cost,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

variable {r y d : ℝ} {p q : ℕ}

theorem up (hr : 0 ≤ r) (hy : 0 ≤ y) (hq : (q : ℝ) * y ≤ d) (h : p ≤ q) :
    cost r y d p ≤ cost r y d q := by
  induction q, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    have hn : (n:ℝ)*y ≤ d :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hy).trans hq
    apply (ih hn).trans
    rw [← sub_nonneg,step]
    exact mul_nonneg (mul_nonneg (pow_nonneg hr _) (sq_nonneg _)) (sub_nonneg.mpr hq)

theorem down (hr : 0 ≤ r) (hy : 0 ≤ y) (hp : d ≤ (p + 1 : ℕ) * y) (h : p ≤ q) :
    cost r y d q ≤ cost r y d p := by
  induction q, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    apply le_trans _ ih
    rw [← sub_nonpos,step]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hr _) (sq_nonneg _))
      (sub_nonpos.mpr (hp.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_succ h) hy)))

/-- The same adjacent pair maximizes the support at every ratio. -/
theorem best (hr : 0 ≤ r) (hy : 0 ≤ y) (hl : (p : ℝ) * y ≤ d)
    (hu : d ≤ (p + 1 : ℕ) * y) (q : ℕ) : cost r y d q ≤ cost r y d p := by
  rcases le_total q p with h | h
  · exact up hr hy hl h
  exact down hr hy hu h

theorem power (hr : 0 ≤ r) (hy : 0 ≤ y) (k p : ℕ) :
    cost r y (k*y) p ≤ y*r^k := by
  have h := best (p := k) hr hy (le_refl _) (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_succ k) hy) p
  simpa [cost,mul_comm] using h

theorem strict {k : ℕ} (hr : 0 < r) (hne : r ≠ 1) (hy : 0 < y)
    (hk : k < p ∨ p + 1 < k) :
    cost r y (k*y) p < y*r^k := by
  have positive (i : ℕ) := mul_pos (pow_pos hr i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  rcases hk with h | h
  · have eq := step r y (k*y) k
    have hn : cost r y (k*y) (k+1) - cost r y (k*y) k < 0 := by
      rw [eq]
      exact mul_neg_of_pos_of_neg (positive _) (sub_neg.mpr (mul_lt_mul_of_pos_right
        (by exact_mod_cast Nat.lt_succ_self k) hy))
    exact (down hr.le hy.le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show k ≤ k+1+1 by omega)) hy.le) h).trans_lt
        ((sub_neg.mp hn).trans_le (power hr.le hy.le k k))
  · have hp : 0 < cost r y (k*y) (p+1) - cost r y (k*y) p := by
      rw [step]
      exact mul_pos (positive _) (sub_pos.mpr (mul_lt_mul_of_pos_right
        (by exact_mod_cast h) hy))
    exact (sub_pos.mp hp).trans_le (power hr.le hy.le k (p+1))

theorem adjacent (r y d : ℝ) (p : ℕ) :
    cost r y d p = ((p + 1 : ℕ) * y-d)*r^p + (d-p*y)*r^(p+1) := by
  simp only [cost,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

end
end SPR.N9.Adjacent
