import SPR.N9.SupportCut.Physical

/-!
# Two exterior readings of a sextic

Divide twice by monic linear factors. Their order is fixed as c then j.
Neither exterior value is discarded, even for a zero at a pole.
-/
namespace SPR.N9.CutPrice
noncomputable section
open Polynomial

variable {Y : ℝ[X]} {c j : ℝ} {n : ℕ}

def takeRoot (Y : ℝ[X]) (c : ℝ) := Y /ₘ (X - C c)

def body (Y : ℝ[X]) (c j : ℝ) := takeRoot (takeRoot Y c) j

theorem size (h : Y.natDegree ≤ n + 1) (z : ℝ) :
    (takeRoot Y z).natDegree ≤ n := by
  rw [takeRoot, natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C]
  omega

theorem height (h : Y.natDegree ≤ n + 1) (z : ℝ) :
    (takeRoot Y z).coeff n = Y.coeff (n + 1) := by
  have hn : (takeRoot Y z).coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt
    (Nat.lt_succ_of_le (size h z))
  unfold takeRoot at *
  rw [coeff_divByMonic_X_sub_C_rec Y z n, hn, mul_zero, add_zero]

theorem read (Y : ℝ[X]) (z t : ℝ) :
    Y.eval t = Y.eval z + (t - z) * (takeRoot Y z).eval t := by
  have e := congrArg (eval t) (Y.modByMonic_add_div (X - C z))
  rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at e
  exact e.symm

theorem exterior {t : ℝ} (hc : c < t) (hj : t < j) :
    Y.eval t / SupportCut.base c j t =
      (Y.eval c / (j - c)) / (t - c) + (Y.eval j / (j - c)) / (j - t) -
        (body Y c j).eval t := by
  have a := sub_pos.mpr hc
  have b := sub_pos.mpr hj
  have d := sub_pos.mpr (hc.trans hj)
  rw [read Y c t, read Y c j, read (takeRoot Y c) j t]
  unfold SupportCut.base body
  field_simp
  ring

end
end SPR.N9.CutPrice
