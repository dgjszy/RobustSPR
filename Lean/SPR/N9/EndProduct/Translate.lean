import SPR.N9.ThirdCost.Slope
import SPR.N9.Return.Width

/-!
# The actual translated cubic width including the case of zero shift
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

abbrev shift := taylor M.a M.Dₒ

theorem cubic_shift : M.shift.natDegree ≤ 3 := by
  rw [shift,natDegree_taylor]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change ((M.H true-M.H false).coeff i) = 0
  rw [coeff_sub]
  rcases (show 4 ≤ i by omega).eq_or_lt with h|h
  · subst i
    rw [H,M.monic,M.monic,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt ((M.edge true true).trans_lt h),
    coeff_eq_zero_of_natDegree_lt ((M.edge true false).trans_lt h),sub_self]

theorem shift_positive (i : ℕ) : 0 ≤ M.shift.coeff i := by
  rw [shift,taylor_coeff,eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro j _
  rw [hasseDeriv_coeff]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (M.widths true _)) (pow_nonneg M.init _)

theorem eval_shift (t : ℝ) : M.shift.eval (t-M.a) =
    (M.H true).eval t - (M.H false).eval t := by
  rw [shift,taylor_eval,sub_add_cancel]
  exact eval_sub (p := M.H true) (q := M.H false) t

theorem shift_eta : M.shift.eval (M.η-M.a) =
    (M.η-M.ξ)*(M.η-M.A)*(M.η-M.N)*(M.η-M.W) := by
  rw [M.eval_shift,M.H_high,M.H_low,sub_self,zero_mul,zero_mul,zero_mul,sub_zero]

theorem shift_B : M.shift.eval (M.B-M.a) =
    (M.B-M.ξ)*(M.B-M.A)*(M.B-M.N)*(M.B-M.W) := by
  rw [M.eval_shift,M.H_high,M.H_low,sub_self,mul_zero,zero_mul,zero_mul,sub_zero]

theorem shift_zero : M.shift.eval 0 =
    (M.ξ-M.a)*(M.A-M.a)*(M.N-M.a)*(M.W-M.a) -
    (M.η-M.a)*(M.B-M.a)*(M.L-M.a)*(M.o-M.a) := by
  have h := M.eval_shift M.a
  rw [sub_self,M.H_high,M.H_low] at h
  rw [h]
  simp only [← neg_sub M.a M.ξ,← neg_sub M.a M.A,← neg_sub M.a M.N,← neg_sub M.a M.W,
    ← neg_sub M.a M.η,← neg_sub M.a M.B,← neg_sub M.a M.L,← neg_sub M.a M.o,
    neg_mul,mul_neg,neg_neg]

end
end SPR.N9.LastSeven.Face
