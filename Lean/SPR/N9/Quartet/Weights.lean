import SPR.N9.Quartet.RealWidth

/-!
# Read only the top two of the five ordinary coefficients
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)


open SPR.N8.Tail56 (mean)

theorem pieces {t : ℝ} (ht : 0 < t) :
    t ^ 3 * L.W.coeff 3 + t ^ 4 * L.W.coeff 4 ≤ L.W.eval t ∧
    3 * t ^ 3 * L.W.coeff 3 + 4 * t ^ 4 * L.W.coeff 4 ≤ mean L.W t * L.W.eval t ∧
    mean L.W t * L.W.eval t ≤ 3 * L.W.eval t + t ^ 4 * L.W.coeff 4 := by
  have hd := L.widths
  have hp := L.positive ht
  have ha := L.W.natDegree_derivative_le
  rw [mean,div_mul_cancel₀ _ hp.ne',eval_eq_sum_range' (show L.W.natDegree < 5 by omega),
    eval_eq_sum_range' (show L.W.derivative.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have h₀ := L.odd.coeff 0
  have h₁ := mul_nonneg ht.le (L.odd.coeff 1)
  have h₂ := mul_nonneg (sq_nonneg t) (L.odd.coeff 2)
  constructor
  · linarith only [h₀,h₁,h₂]
  constructor <;> linarith only [h₀,h₁,h₂]

theorem weighted :
    3 * L.m ^ 3 * L.W.coeff 3 + 4 * L.m ^ 4 * L.W.coeff 4 ≤ L.degreeMean * L.W.eval L.m :=
  (L.pieces L.mpos).2.1

end Frame

end
end SPR.N9.Quartet
