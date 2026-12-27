import SPR.General.Loss.Width
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Coefficientwise bounds for an actual member on its two axes

The proof uses the sign of each ordinary coefficient separately. It also
applies to singleton coefficients and to the leading term.
-/

namespace SPR.General.Loss

open Polynomial RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {a b : ℝ[X]}

/-- Both endpoint inequalities hold before evaluation. -/
theorem coeff_bounds (ha : K.Contains a) (e : Bool) (k : ℕ) :
    (edge K e false).coeff k ≤ (axial e a).coeff k ∧
      (axial e a).coeff k ≤ (edge K e true).coeff k := by
  rw [edge,edge,axial_coeff,axial_coeff,axial_coeff]
  by_cases hk : 2*k + e.toNat < n
  · let j : Fin n := ⟨2*k + e.toNat,hk⟩
    have hj : j.val / 2 = k := by cases e <;> dsimp [j] <;> omega
    change (-1)^k * (corner K false false).coeff j ≤ (-1)^k * a.coeff j ∧
      (-1)^k * a.coeff j ≤ (-1)^k * (corner K true true).coeff j
    rw [corner_coeff,corner_coeff,hj]
    rcases Nat.mod_two_eq_zero_or_one k with h|h
    · simpa [h,(Nat.even_iff.mpr h).neg_one_pow] using ha.2.2 j
    simpa [h,(Nat.odd_iff.mpr h).neg_one_pow] using (ha.2.2 j).symm
  rw [coincident_top (corner_mem K false false) ha (le_of_not_gt hk),
    coincident_top (corner_mem K true true) ha (le_of_not_gt hk)]
  exact ⟨le_rfl,le_rfl⟩

theorem eval_mono_of_coeff (h : ∀ i, a.coeff i ≤ b.coeff i) {t : ℝ} (ht : 0 ≤ t) :
    a.eval t ≤ b.eval t := by
  rw [← sub_nonneg,← eval_sub,eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_sub]
  exact mul_nonneg (sub_nonneg.mpr (h i)) (pow_nonneg ht _)

theorem edge_bounds (ha : K.Contains a) (e : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (edge K e false).eval t ≤ (axial e a).eval t ∧
      (axial e a).eval t ≤ (edge K e true).eval t :=
  ⟨eval_mono_of_coeff (fun i ↦ (coeff_bounds ha e i).1) ht,
    eval_mono_of_coeff (fun i ↦ (coeff_bounds ha e i).2) ht⟩

/-- Nonnegative physical widths remain nonnegative after translation. -/
theorem width_shift {c : ℝ} (hc : 0 ≤ c) (K : Box n) (e : Bool) (i : ℕ) :
    0 ≤ (taylor c (width K e)).coeff i := by
  rw [taylor_coeff,eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro j _
  rw [hasseDeriv_coeff]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (width_nonneg K e _)) (pow_nonneg hc _)

end
end SPR.General.Loss

