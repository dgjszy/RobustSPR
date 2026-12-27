import Mathlib.Tactic

/-!
# A scalar loss of one eighth

Compare coefficients in the nonnegative variable y. In the quadratic
coefficient the worst value of O is δ, so no optimization in y remains.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

theorem eighth {S d o e y : ℝ} (hs : 0 < S) (hd : 0 ≤ d)
    (ho : d ≤ o) (he : 0 < e) (hy : 0 ≤ y)
    (hb : 2 * o * d ≤ (o - e) * (S + o + d)) :
    (1 + e * y) ^ 2 ≤ (1 + S * y / 8) * (1 + o * y) * (1 + (o - d) * y) := by
  have hp : 0 < S+2*d := by positivity
  let b := 2*d^2/(S+2*d)
  have hh : b*(S+2*d) = 2*d^2 := div_mul_cancel₀ _ hp.ne'
  have h₁ : b ≤ o-e := by
    apply le_of_mul_le_mul_right _ (show 0 < S+o+d by linarith only [hp,ho])
    refine le_trans ?_ hb
    apply le_of_mul_le_mul_right _ hp
    linarith only [congrArg (fun x => x*(S+o+d)) hh,
      mul_nonneg (mul_nonneg hd (sub_nonneg.mpr ho)) (add_nonneg hs.le hd)]
  have h₂ : 0 ≤ S/8-d+2*b := by
    apply nonneg_of_mul_nonneg_left _ hp
    linarith only [hh,sq_nonneg (4*d-3*S/4),sq_nonneg S]
  have h₃ : (d-b)^2 ≤ S*d/8 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    have ht : (d-b)*(S+2*d) = d*S := by linarith only [hh]
    rw [← mul_pow,ht]
    linarith only [mul_nonneg (mul_nonneg hs.le hd) (sq_nonneg (S-2*d))]
  have h₄ : e^2 ≤ o*(o-d)+S/8*(2*o-d) := by
    refine (pow_le_pow_left₀ he.le (show e ≤ o-b by linarith only [h₁]) 2).trans ?_
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr ho)
      (show 0 ≤ S/4-d+2*b by linarith only [hs,h₂])]
  have h₅ : 2*e ≤ S/8+2*o-d := by linarith only [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg y),
    mul_le_mul_of_nonneg_right h₅ hy,
    mul_nonneg (mul_nonneg hs.le (hd.trans ho))
      (mul_nonneg (sub_nonneg.mpr ho) (pow_nonneg hy 3))]

end
end SPR.N8.Vertical
