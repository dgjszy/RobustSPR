import SPR.N9.PeakCone.Mix

/-!
# Spending above the common baseline requires the constant monomial
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Params
variable (P : Params)

theorem base_le (w : P.Window) : P.base ≤ P.a^2 := by
  apply max_le (sq_nonneg _)
  rcases lt_or_ge P.e 2 with h | h
  · exact P.gap_bound (by norm_num) (mid_ten P.a1.le w.low h)
  apply le_trans _ (sq_nonneg _)
  apply div_nonpos_of_nonpos_of_nonneg _ (P.fee_pos 3 (by norm_num : (0:ℝ) ≤ 10)).le
  norm_num [total,slope,bend,N]
  nlinarith [P.ep,P.a1]

theorem under {m : ℕ} (w : P.Window) (hl : P.l ≤ 10) (hm : P.live m)
    (hne : m ≠ 4) : P.reward m P.l ≤ P.base := by
  refine (P.rise P.lp.le hl (increasing hm.1 P.a1.le w.low hm.2)).trans ?_
  obtain ⟨h,_⟩ := hm
  rcases h with rfl | rfl | rfl
  · rcases le_or_gt (P.reward 2 10) 0 with h | h
    · exact h.trans P.bp
    · exact (P.low_two w h).trans (le_max_right _ _)
  · exact le_max_right _ _
  · contradiction

theorem surplus {m : ℕ} (w : P.Window) (hl : P.l ≤ 10) (hm : P.live m)
    (hr : P.a^2 < P.reward m P.l) : m = 4 ∧ P.a < 10/7 ∧
    0 < P.diff P.l ∧ P.diff P.l ≤ P.diff 10 := by
  have h4 : m = 4 := by
    by_contra h
    exact hr.not_ge ((P.under w hl hm h).trans (P.base_le w))
  subst m
  have hs := P.rise P.lp.le hl (increasing hm.1 P.a1.le w.low hm.2)
  have hd := sub_pos.mpr ((P.base_le w).trans_lt hr)
  refine ⟨rfl,?_,?_,?_⟩
  · by_contra! h
    exact (hr.trans_le hs).not_ge (P.gap_bound (by norm_num) (high_ten h w.low w.high))
  · rw [diff,← P.balance 4 P.lp.le,← sub_mul]
    exact mul_pos hd (P.fee_pos 4 P.lp.le)
  · have hf : P.fee 4 P.l ≤ P.fee 4 10 := by
      apply div_le_div_of_nonneg_right _ (P.pr 4).le
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg P.dz.le _)
    rw [diff,diff,← P.balance 4 P.lp.le,← P.balance 4 (by norm_num : (0:ℝ) ≤ 10),
      ← sub_mul,← sub_mul]
    exact mul_le_mul (sub_le_sub hs le_rfl) hf (P.fee_pos 4 P.lp.le).le (hd.le.trans
      (sub_le_sub hs le_rfl))

end Params

end
end SPR.N9.PeakCone
