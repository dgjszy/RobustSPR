import SPR.General.FiniteContactMoment
import Mathlib.Tactic

/-!
# Extrapolate the alternating signs before the first node

One extra node in the zero moment identity handles all weak inequalities.
The test need not be nonzero at any support point.
-/

namespace SPR.General.Loss

open Polynomial

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {p : ℝ[X]} {a : ℝ}

/-- For an ordered list of n + 1 readings, signs alternating from plus force
a nonnegative value before the first node. Zeros are permitted at all nodes. -/
theorem before_first (hx : StrictMono x) (ha : a < x 0)
    (hd : p.natDegree ≤ n) (hs : ∀ i, 0 ≤ (-1 : ℝ) ^ i.val * p.eval (x i)) :
    0 ≤ p.eval a := by
  let y : Fin (n + 2) → ℝ := Fin.cons a x
  have hy : StrictMono y := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i =>
      exact hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  let D := nodeDenominator y
  have hsign (i : Fin (n + 2)) : 0 < (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ i.val * D i) := by
    have he : n + 1 = n + 2 - 1 - i.val + i.val := by omega
    have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by rw [← mul_pow]; norm_num
    rw [he,pow_add,mul_assoc,← mul_assoc ((-1 : ℝ) ^ i.val),hsq,one_mul]
    exact signed_nodeDenominator_pos hy i
  have ht := sum_eval_div_nodeDenominator hy.injective hd
  have hsum : ∑ i, (-1 : ℝ) ^ (n + 1) * (p.eval (y i) / D i) = 0 := by
    rw [← Finset.mul_sum,show ∑ i, p.eval (y i) / D i = 0 from ht,mul_zero]
  have he (i : Fin (n + 2)) :
      (-1 : ℝ) ^ (n + 1) * (p.eval (y i) / D i) =
      ((-1 : ℝ) ^ i.val * p.eval (y i)) /
        ((-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ i.val * D i)) := by
    apply (eq_div_iff (hsign i).ne').mpr
    have he : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [show (-1 : ℝ) ^ (n + 1) * (p.eval (y i) / D i) *
        ((-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ i.val * D i)) =
        ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) * (-1 : ℝ) ^ i.val *
          (p.eval (y i) / D i * D i) by ring,
        he,one_mul,div_mul_cancel₀ _ (nodeDenominator_ne_zero hy.injective i)]
  rw [Fin.sum_univ_succ,he] at hsum
  have hnon : ∑ i : Fin (n + 1), (-1 : ℝ) ^ (n + 1) *
      (p.eval (y i.succ) / D i.succ) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [he]
    apply div_nonpos_of_nonpos_of_nonneg _ (hsign _).le
    simp only [Fin.val_succ,pow_succ,y,Fin.cons_succ,mul_neg_one,neg_mul]
    exact neg_nonpos.mpr (hs i)
  rw [Fin.val_zero,pow_zero,one_mul,one_mul,show y 0 = a from rfl] at hsum
  have hh := hsign 0
  rw [Fin.val_zero,pow_zero,one_mul] at hh
  apply (by simpa only [zero_mul] using (le_div_iff₀ hh (a := (0:ℝ)) (b := p.eval a)).mp :
    0 ≤ p.eval a / ((-1:ℝ) ^ (n + 1) * D 0) → 0 ≤ p.eval a)
  linarith only [hsum,hnon]

end SPR.General.Loss

