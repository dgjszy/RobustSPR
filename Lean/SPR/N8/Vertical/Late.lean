import SPR.N8.Vertical.Tangent

/-!
# A bound on the second transformed radius from the physical slope
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

theorem late (h : Early P.toLayout Q) :
    P.M.rate P.y < 1 / (P.y - P.c) + 1 / (P.y - P.d) := by
  have h₁ := P.early_radius h
  have hy := P.bw.trans P.wy
  have he : P.L.p < P.y^2 := by
    rw [pow_two]
    exact h₁.trans (mul_lt_mul_of_pos_right (P.ab.trans hy) P.bp |>.trans
      (mul_lt_mul_of_pos_left hy P.yp))
  have hh : 1/P.y < P.L.rate P.y := by
    rw [Pair.rate,div_lt_div_iff₀ P.yp (P.both P.yp P.qy).1]
    unfold Pair.val quad
    linarith only [he]
  have hv := P.vw.trans P.wy
  have hu := P.uw.trans P.wy
  have hr := P.rc.trans P.cu
  have h₂ := one_div_le_one_div_of_le (sub_pos.mpr hu) (sub_le_sub_left hr.le P.y)
  have h₃ := one_div_le_one_div_of_le (sub_pos.mpr hu) (sub_le_self P.y P.up.le)
  have h₄ := one_div_le_one_div_of_le (sub_pos.mpr hv) (sub_le_self P.y P.vp.le)
  have h₅ := one_div_neg.mpr (sub_neg.mpr P.yj)
  linear_combination P.tangent + P.slope_cap + hh + h₂ + h₃ + 2*h₄ + h₅

/-- A direct comparison of the two pole values, with no root-type split. -/
theorem disk_late (h : Early P.toLayout Q) :
    P.M.val P.c * (P.y - P.d) ^ 2 < P.M.val P.d * (P.y - P.c) ^ 2 := by
  have he := P.late h
  have := sub_pos.mpr P.cy
  have := sub_pos.mpr P.dy
  have := (P.both P.yp P.qy).2
  unfold Pair.rate at he
  field_simp at he
  have ht := mul_lt_mul_of_pos_left he (sub_pos.mpr P.cd)
  unfold Pair.val quad at ht ⊢
  linarith only [ht]

end Sheets

end
end SPR.N8.Vertical
