import SPR.N9.LinePrice.Bend

/-!
# Bracketing when the line slope need not exceed the quartic width

Only the zero to the left of the first pin may have negative coordinate.
There the positivity of the width follows from the cut equation itself.
-/

namespace SPR.N9.LinePrice.Data.Reduction
noncomputable section
open SPR.N8
variable {D : Data} (Q : D.Reduction)

theorem at_zero {t : ℝ} (hz : Q.B t = 0) (he : 0 < D.E t) : 0 ≤ Q.J t := by
  apply nonneg_of_mul_nonneg_right _ he
  rw [Q.right, hz, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
  exact mul_nonneg (sq_nonneg _) (D.nn _)

theorem earlier_zero {t : ℝ} (hz : Q.B t = 0) (ht : t < D.a) : 0 ≤ Q.J t := by
  apply Q.at_zero hz
  have hv := Q.cut t
  rw [hz, mul_zero, sub_eq_zero] at hv
  rw [← hv, R, D.line]
  have hx := (ht.trans D.ab).trans D.bx
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans D.ab)))
    (sub_neg.mpr (hx.trans D.xm))) (mul_neg_of_pos_of_neg D.up (sub_neg.mpr (hx.trans D.right)))

theorem at_pivot : Q.J D.pivot ≤ 0 := by
  have ht := D.τx.trans D.right
  apply nonpos_of_mul_nonpos_right _ (D.wide _ ht.le)
  rw [Q.right, D.line, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
  exact sub_nonpos.mpr (mul_nonneg (sq_nonneg _) (D.ray _ (D.τp.trans_lt ht)))

theorem negative {t : ℝ} (ht : D.x < t) (hr : D.R t = 0) : Q.B t < 0 := by
  have hz := D.τx.trans ht
  have hv : 0 < D.V t := mul_pos (sub_pos.mpr hz) (sub_pos.mpr ht)
  apply neg_of_mul_neg_right _ hv.le
  rw [← Q.cut, hr]
  exact sub_neg.mpr (D.wide _ hz.le)

theorem pivot_cut : Q.B D.pivot < 0 := Q.negative D.right (by simp [R, D.line])

theorem initial_cut : 0 < Q.B D.a := by
  have hv : D.V D.a < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr D.τa) (sub_neg.mpr (D.ab.trans D.bx))
  apply pos_of_mul_neg_right _ hv.le
  rw [← Q.cut, show D.R D.a = 0 by simp [R, U]]
  exact sub_neg.mpr (D.wide _ D.τa.le)

theorem last_zero (hc : D.w < D.u) :
    ∃ t, D.pivot < t ∧ 0 ≤ Q.J t := by
  have hz : Q.B (max D.m D.pivot) < 0 := by
    rcases max_choice D.m D.pivot with h | h
    · rw [h]
      exact Q.negative D.xm (by simp [R, U])
    · rw [h]
      exact Q.pivot_cut
  obtain ⟨v, hv, hp⟩ := later Q.shape (sub_pos.mpr hc) (max D.m D.pivot)
  obtain ⟨t, ht, _, he⟩ := Q.shape.root hv hz hp
  obtain ⟨hm, hh⟩ := max_lt_iff.mp ht
  exact ⟨t, hh, Q.at_zero he (D.wide _ (D.τm.trans hm).le)⟩

end
end SPR.N9.LinePrice.Data.Reduction
