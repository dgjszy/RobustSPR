import SPR.N8.Horizontal.Interpolation

/-!
# Growth after removing the last contact from the late pair
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

theorem first_sq :
    P.toLayout.first ^ 2 =
      ((P.c - P.b) / (P.c - P.α)) ^ 2 * P.L.val P.c * (P.M.val P.c / (P.y - P.c) ^ 2) := by
  have h₁ := sub_pos.mpr P.αc
  have h₂ := sub_pos.mpr P.cu
  have h₃ := sub_pos.mpr P.cv
  have h₄ := sub_pos.mpr P.cy
  have ht := P.value (t := P.c) (by simp [third])
  rw [sq,sub_sq_comm P.a,sub_sq_comm P.b] at ht
  unfold Layout.first
  generalize P.c-P.a = a, P.c-P.b = b, P.c-P.α = p, P.w-P.c = w, P.u-P.c = u,
    P.v-P.c = v, P.y-P.c = y, P.L.val P.c = l, P.M.val P.c = m at *
  field_simp
  linarith only [congrArg (fun t => t*b^2) ht]

theorem last_sq :
    P.toLayout.last ^ 2 =
      ((P.d - P.b) / (P.d - P.α)) ^ 2 * P.L.val P.d * (P.M.val P.d / (P.y - P.d) ^ 2) := by
  have h₁ := sub_pos.mpr (P.αc.trans P.cd)
  have h₂ := sub_pos.mpr P.ud
  have h₃ := sub_pos.mpr P.vd
  have h₄ := sub_pos.mpr P.dy
  have ht := P.value (t := P.d) (by simp [third])
  rw [sq,sub_sq_comm P.a,sub_sq_comm P.b,sub_sq_comm P.u,sub_sq_comm P.v] at ht
  unfold Layout.last
  generalize P.d-P.a = a, P.d-P.b = b, P.d-P.α = p, P.w-P.d = w, P.d-P.u = u,
    P.d-P.v = v, P.y-P.d = y, P.L.val P.d = l, P.M.val P.d = m at *
  field_simp
  linarith only [congrArg (fun t => t*b^2) ht]

theorem late_increases : P.M.val P.c / (P.y - P.c) ^ 2 ≤ P.M.val P.d / (P.y - P.d) ^ 2 := by
  have h₁ := sub_pos.mpr P.cy
  have h₂ := sub_pos.mpr P.dy
  have h₃ := sub_pos.mpr (P.cy.trans P.late)
  have h₄ := sub_pos.mpr (P.dy.trans P.late)
  have ht : (P.M.m-P.c)/(P.y-P.c) ≤ (P.M.m-P.d)/(P.y-P.d) := by
    rw [div_le_div_iff₀ h₁ h₂]
    linarith only [mul_pos (sub_pos.mpr P.late) (sub_pos.mpr P.cd)]
  have hh := pow_le_pow_left₀ (div_pos h₃ h₁).le ht 2
  rw [div_pow,div_pow,div_le_div_iff₀ (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)] at hh
  have he := P.M.bound (P.cp.trans (P.cy.trans P.late)).le
  have hk := mul_nonneg (sub_nonneg.mpr he)
    (sub_nonneg.mpr (pow_le_pow_left₀ h₂.le (sub_le_sub_left P.cd.le P.y) 2))
  rw [div_le_div_iff₀ (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)]
  unfold Twin.Pair.val Twin.quad
  linarith only [hh,hk]

theorem growth : P.toLayout.first ≤ P.toLayout.last := by
  have h : (P.c-P.b)/(P.c-P.α) ≤ (P.d-P.b)/(P.d-P.α) := by
    rw [div_le_div_iff₀ (sub_pos.mpr P.αc) (sub_pos.mpr (P.αc.trans P.cd))]
    linarith only [mul_pos (sub_pos.mpr P.αb) (sub_pos.mpr P.cd)]
  have ht : P.L.val P.c ≤ P.L.val P.d := by
    rw [← sub_nonneg,P.L.delta]
    exact mul_nonneg (sub_nonneg.mpr P.cd.le) (by linarith only [P.early,P.ac,P.cd])
  have hp := P.cp.trans P.cd
  apply le_of_sq_le_sq _ P.last_pos.le
  rw [P.first_sq,P.last_sq]
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (div_pos (sub_pos.mpr P.bc) (sub_pos.mpr P.αc)).le h 2)
      ht (P.L.nn P.cp.le) (sq_nonneg _)) P.late_increases
      (div_nonneg (P.M.nn P.cp.le) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (P.L.nn hp.le))

end Data

end
end SPR.N8.Horizontal
