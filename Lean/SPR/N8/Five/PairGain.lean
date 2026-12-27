import SPR.N8.Five.Gain
import SPR.N8.Twin.Tangent

/-!
# Monotonicity across the chord for the residual divided by t
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin

def pairDiv (L : Pair) (t : ℝ) := L.val t/t

theorem pairDerivative (L : Pair) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pairDiv L) (1 - L.p / t ^ 2) t := by
  convert! (L.deriv t).fun_div (hasDerivAt_id' t) ht.ne' using 1
  unfold Pair.val quad
  field_simp
  ring

theorem pairGain (L : Pair) {m p χ k : ℝ} (h₁ : 0 < m) (h₂ : m < p)
    (hc : 0 < χ) (hd : χ < 1) (hk : 0 < k)
    (hm : 0 < L.val m) (hu : L.p < m * p) : Gain m p χ k (pairDiv L) := by
  have hp := h₁.trans h₂
  have hg : pairDiv L m ≤ pairDiv L p := by
    rw [pairDiv,pairDiv,div_le_div_iff₀ h₁ hp]
    unfold Pair.val quad
    linarith only [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr hu)]
  have hf : 0 ≤ 1-L.p/p^2 := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [hu,mul_lt_mul_of_pos_right h₂ hp]
  refine ⟨div_pos hm h₁,hg,_,_,pairDerivative L h₁,pairDerivative L hp,hf,?_⟩
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg zero_le_two (sub_nonneg.mpr hg)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have ht : χ^2 ≤ 1 := by nlinarith
  apply le_trans _ (mul_le_of_le_one_left hf ht)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_left L.pp.le (by positivity) (by gcongr)) _) (sq_nonneg _)

end
end SPR.N8.Five
