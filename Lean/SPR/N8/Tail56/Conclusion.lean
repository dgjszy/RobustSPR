import SPR.N8.Tail56.Aggregate
import SPR.N8.Tail56.Match
import SPR.N8.Tail56.Combine

/-!
# The derivative comparison on the contact curve has the opposite sign
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

open Five

theorem conclusion (D : Data) (h : Touch D false)
    (hl : 2 * D.m < D.l) (k : ℝ)
    (hk : if fast D then 0 ≤ k ∧ k < 4 else bound D ≤ k ∧ k < 3) :
    sum D (fast D) D.p 1 (2 - k) ≤
      sum D (fast D) D.m (left (fast D) (z D) k) (right (fast D) (z D) k) := by
  have hh := aggregate D h hl k hk
  have hf : 0 < factor (fast D) D.m D.p D.h D.l := by
    have := D.pm'
    have := D.ppos
    have := D.lpos
    have := D.hpos
    have ht : 0 < 1-D.m/D.p := sub_pos.mpr (z1 D)
    unfold factor
    positivity
  have hw := D.ew.pos _ D.pm'
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hf
  apply nonneg_of_mul_nonneg_left _ (inv_pos.mpr hw)
  rw [← div_eq_mul_inv]
  unfold sum
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
  apply hh.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  have ht := matching (fast D) D.pm' D.mp D.hpos D.lpos k i
  unfold identity at ht
  unfold share height z w
  simp only [div_eq_mul_inv] at ht ⊢
  linear_combination -(coeff D.E i)*(D.E.eval D.m)⁻¹*ht

end Price

end
end SPR.N8.Tail56
