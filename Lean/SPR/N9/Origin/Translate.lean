import SPR.N9.Shift.Chords
import SPR.N9.Shift.Signs
import SPR.N8.Central.Readings
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Translation preserves the entire nonnegative ordinary width cone
-/

namespace SPR.N9.Origin

noncomputable section


open Polynomial Ratio SPR.N8

variable {w : ℝ[X]} {e a b c : ℝ}

theorem moved (w : ℝ[X]) (e a : ℝ) : (taylor e w).eval (a-e) = w.eval a := by
  rw [taylor_eval,sub_add_cancel]

theorem moved_growth (w : ℝ[X]) (e a b : ℝ) :
    growth (a-e) (b-e) (taylor e w) = growth a b w := by
  rw [growth,moved,moved,growth]

theorem moved_step (e a b c : ℝ) : step (a-e) (b-e) (c-e) = step a b c := by
  simp only [step,sub_sub_sub_cancel_right]

theorem moved_zero (e a b : ℝ) : step (a-e) (b-e) 0 = step a b e := by
  simp only [step,sub_zero]

theorem moved_top {n : ℕ} (h : w.natDegree ≤ n) (e : ℝ) :
    (taylor e w).coeff n = w.coeff n := by
  rcases h.eq_or_lt with rfl|h
  · exact coeff_taylor_natDegree _ _
  rw [coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt
    ((natDegree_taylor w e).trans_lt h)]

theorem moved_width (he : 0 < e) (hw : Middle.Width w) : Middle.Width (taylor e w) := by
  refine ⟨(natDegree_taylor w e).trans_le hw.degree,fun i ↦ ?_,fun t ht ↦ ?_⟩
  · rw [taylor_coeff,eval_eq_sum_range]
    apply Finset.sum_nonneg
    intro j _
    rw [hasseDeriv_coeff]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw.coeff _)) (pow_nonneg he.le _)
  rw [taylor_eval]
  exact hw.pos _ (add_pos ht he)

end
end SPR.N9.Origin

