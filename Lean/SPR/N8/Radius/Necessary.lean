import SPR.N8.Radius.Spill
import SPR.N8.Radius.Gap

/-!
# Necessary contribution of the constant coefficient
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

theorem needed (h : Small P.toFrame) (B : Budget P) :
    4 * P.A < 5 ∧ 1 < P.ℓ ∧
      2 * P.β * P.S P.L P.t < 5 * P.even 0 P.t * P.V 4 := by
  have ht (i : Fin 5) (hi : i ≠ 0) := sent P h (by norm_num : (0:ℝ) ≤ 4) i (smallIndex B i hi)
  have hp := P.sp (P.range' (later P)).1 ((P.range' (later P)).2.trans P.tl)
  have hs : 4*P.A < 5 ∧ 1 < P.ℓ := by
    by_contra! he
    have hx : 5 ≤ 4*P.A ∨ P.ℓ ≤ 1 := or_iff_not_imp_left.mpr (fun k => he (lt_of_not_ge k))
    apply unpaid P h B (d := 5) (r := 0) (by norm_num)
    · unfold floor
      linarith only [beta h]
    · intro i hi
      apply le_trans (ht i hi)
      unfold floor
      gcongr
      · exact nonneg P i
      · exact P.spos'.le
      · norm_num
    · rw [zero_mul,zero_mul,add_zero]
      exact sent P h (by norm_num) 0 (fun _ => largeIndex B hx)
  refine ⟨hs.1,hs.2,?_⟩
  by_contra! hn
  apply unpaid P h B (r := 2*P.β) (by norm_num) _ ht
  · have hv : P.bend 4 ≤ P.V 4 := boundBend P (by linarith only [B.small])
    have ha : 0 ≤ floor P 4 := by unfold floor; positivity
    have hx := mul_nonneg (mul_nonneg ha P.spos'.le) (nonneg P 0)
    norm_num only [Fin.val_zero,Nat.cast_zero,sub_zero]
    unfold before at hx ⊢
    linarith only [mul_le_mul_of_nonneg_left hn hp.le,hx,
      mul_le_mul_of_nonneg_left hv (mul_nonneg hp.le (P.even_nn 0))]
  · unfold floor
    linarith only [beta h,mul_pos (sub_pos.mpr P.Ap) (show 0 < P.A+1 by linarith only [P.Ap])]

end
end SPR.N8.Radius
