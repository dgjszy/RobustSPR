import SPR.N8.Reverse567.Physical
import SPR.N8.Reverse567.Coefficients

/-!
# Reading the five high coefficients from the same ordinary widths
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {B : Frame} {m : ℝ}

/-- The degree bounds and all coefficient signs are inherited from the box. -/
theorem Origin.coefficients (M : Origin W B m) (H : B.Data) : B.Coefficients := by
  have hs : 0 < scale W := by
    have he := H.dp 1 zero_lt_one
    exact pos_of_mul_pos_left ((M.oddWidth 1).trans_gt
      (mul_pos M.mp ((W.odd_width true).pos 1 zero_lt_one))) he.le
  have hb : 0 < base W := leading W false
  let d := fun j => m/scale W * (D K true).coeff j
  let e := fun j => (ev true (SPR.N8.evenWidth K)).coeff j / base W
  apply Frame.coefficients (d := d) (e := e)
  · exact fun j => mul_nonneg (div_pos M.mp hs).le ((W.odd_width true).coeff j)
  · exact fun j => div_nonneg ((W.even_width true).coeff j) hb.le
  · intro t
    apply mul_left_cancel₀ hs.ne'
    rw [M.oddWidth,eval_eq_sum_range' (show (D K true).natDegree < 4 from
      Nat.lt_succ_of_le (D_degree _ _))]
    norm_num [d,Finset.sum_range_succ]
    field_simp
  · intro t
    apply mul_left_cancel₀ hb.ne'
    rw [M.evenWidth,eval_eq_sum_range' (Nat.lt_succ_of_le (W.even_width true).degree)]
    norm_num [e,Finset.sum_range_succ]
    field_simp

end
end SPR.N8.Reverse567
