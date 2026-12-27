import SPR.N8.Reverse567.Square

/-!
# The terminal square inequality
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Square

variable (S : Square)

/-- The weights are compared on the same interval 0 < z < L. -/
theorem mass (ht : 0 < S.total) : S.J < S.I := by
  have h := sub_pos.mp (ht.trans S.strict)
  rw [div_lt_div_iff₀ (mul_pos S.gp (sub_pos.mpr S.zl))
    (mul_pos S.lp (add_pos S.zp S.gp))] at h
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos S.zp S.gp) S.lp).le
  linarith only [h,mul_pos (mul_pos S.jp S.lp) (sq_pos_of_pos S.zp),
    mul_pos (mul_pos S.ip S.gp) (sq_pos_of_pos S.zp)]

set_option maxHeartbeats 500000 in
-- Combine the two rational terms over the common positive denominator.
/-- The difference after clearing denominators is a single square. -/
theorem estimate (a b : ℝ) (ha : a ^ 2 = S.I) (hb : b ^ 2 = S.J) :
    (S.L + S.g) * S.bound ≤ (a - b) ^ 2 := by
  have hg := S.gp
  have hl := S.lp
  have hx := add_pos S.zp hg
  have hy := sub_pos.mpr S.zl
  rw [bound,← ha,← hb]
  field_simp
  linarith only [sq_nonneg (a*S.g*(S.L-S.z)-b*S.L*(S.z+S.g))]

/-- The two free terminal contacts have been removed from the upper bound. -/
theorem root (ht : 0 < S.total) :
    Real.sqrt S.J + Real.sqrt ((S.L + S.g) * S.total) < Real.sqrt S.I := by
  have hd := Real.sqrt_lt_sqrt S.jp.le (S.mass ht)
  have he := S.estimate _ _ (Real.sq_sqrt S.ip.le) (Real.sq_sqrt S.jp.le)
  have hp := add_pos S.lp S.gp
  have hr := Real.sqrt_lt_sqrt (mul_pos hp ht).le
    ((mul_lt_mul_of_pos_left S.strict hp).trans_le he)
  rw [Real.sqrt_sq (sub_pos.mpr hd).le] at hr
  linarith only [hr]

end Square

end
end SPR.N8.Reverse567
