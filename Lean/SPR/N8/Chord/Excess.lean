import SPR.N8.Chord.Balance

/-!
# Affine interpolation between zero and X

Use Y < H to bound σ by θX. The interpolation points then give
sums of ordinary squares.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

private theorem endpoints {x b t : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hb : 0 ≤ b) (h : b ≤ x) (ht : 0 ≤ t) :
    (1 - t ^ 2) * (1 - b * x) ≤ 2 * (1 - b * t) * (1 - t * x) := by
  have left := add_nonneg (sq_nonneg (1-t))
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht) (sub_nonneg.mpr hx'))
  have right := add_nonneg (sq_nonneg (1-t*x)) (sq_nonneg (x-t))
  apply le_of_mul_le_mul_left _ hx
  linarith only [mul_nonneg (sub_nonneg.mpr h) left,mul_nonneg hb right]

theorem excess_ge (h : P.switched = false) :
    (1 - P.θ ^ 2) * (P.p - P.D) * (1 - P.invA / P.p * P.X) ≤ P.excess := by
  have hb := div_pos P.lp P.pp
  have hb' : P.invA/P.p < P.X := (div_lt_iff₀ P.pp).mpr
    ((P.l1.trans P.pX).trans_eq (mul_comm _ _))
  have ha := endpoints P.Xp P.X1.le hb.le hb'.le P.θp.le
  have hx := (mul_lt_of_lt_one_right P.θp P.X1).trans P.θ1
  have ht := (mul_lt_of_lt_one_right hb P.θ1).trans (hb'.trans P.X1)
  have hs : 1-P.invA/P.p*P.θ ≤ 1-P.invA*P.W/P.p := by
    rw [div_mul_eq_mul_div]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left P.Wθ.le P.lp.le) P.pp.le) _
  have hy := mul_le_mul hs (sub_le_sub_left (P.σX h) 1)
    (sub_nonneg.mpr hx.le) ((sub_nonneg.mpr ht.le).trans hs)
  unfold excess
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr P.D_lt.le),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr P.D_lt.le)]

theorem combine :
    (P.p - P.invA) * (1 - P.D * P.X / P.p) * (1 - P.θ ^ 2) =
      (1 - P.θ ^ 2) * (1 - P.X) * (P.D - P.invA) +
        (1 - P.θ ^ 2) * (P.p - P.D) * (1 - P.invA / P.p * P.X) := by
  have hp := P.pp
  field_simp
  ring

end
end SPR.N8.Back.Expanded
