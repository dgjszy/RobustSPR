import SPR.N8.Tail56.Mean
import SPR.N8.Five.Data

/-!
# An upper bound on the exponent of the actual quartic even width
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Middle

theorem quartic {E : ℝ[X]} (w : Width E) {t : ℝ} (ht : 0 < t) :
    t * slope E t ≤ 4 := by
  rw [Middle.slope,← mul_div_assoc,div_le_iff₀ (w.pos t ht)]
  have hd := w.degree
  have hh := E.natDegree_derivative_le
  rw [eval_eq_sum_range' (show E.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show E.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  linarith only [w.coeff 0,mul_nonneg (w.coeff 1) ht.le,
    mul_nonneg (w.coeff 2) (sq_nonneg t),mul_nonneg (w.coeff 3) (pow_pos ht 3).le]

def eta (B : Data) := 4-B.m*slope B.E B.m

theorem eta_nn (B : Data) : 0 ≤ eta B := sub_nonneg.mpr (quartic B.ew B.pm')

end
end SPR.N8.Tail56
