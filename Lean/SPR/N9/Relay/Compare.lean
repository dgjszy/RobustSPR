import SPR.N9.Relay.Rise
import SPR.N9.Relay.Loss

/-!
# Comparing the derivative at zero with the reading at the first weak root
-/

namespace SPR.N9.Relay

noncomputable section

namespace Positions

variable (T : Positions)


/-- The two residual slopes are scaled by the first root and the squared
contact products. No assumption of equality of the odd leading coefficients. -/
theorem compare {P Q p q U X : ℝ}
    (hP : Q ≤ P) (hQ : 0 < Q) (hq : 0 < q)
    (h : p * T.lateProd ^ 2 ≤ q * T.earlyProd ^ 2)
    (hX : 0 ≤ T.late ^ 2 + (2 * T.lateSum - X) * U)
    (read : (q - p + 2 * Q * (T.lateSum - T.earlySum) +
      (P - Q) * (2 * T.lateSum - X)) * U ≤
        (Q + q) * T.early ^ 2 - (P + p) * T.late ^ 2) : U < T.H := by
  have hh := T.rise.price T.early_pos T.late_pos hQ hq h
  have hg := mul_nonneg (sub_nonneg.mpr hP) hX
  have ht : p < q := lt_of_mul_lt_mul_right
    (h.trans_lt (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ T.prod_lt T.early_pos.le (by decide : 2 ≠ 0)) hq))
    (sq_nonneg T.lateProd)
  have hd := sub_pos.mpr T.sum_lt
  have hp : 0 < q-p+2*Q*(T.lateSum-T.earlySum) :=
    add_pos (sub_pos.mpr ht) (mul_pos (mul_pos (by norm_num) hQ) hd)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh,hg,read]

end Positions

end
end SPR.N9.Relay

