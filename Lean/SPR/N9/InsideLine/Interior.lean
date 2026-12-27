import SPR.N9.LinePrice.Joint

/-!
# Read the line comparison where the upper spectrum vanishes

The width is evaluated at the same interior point. Cancellation uses
only the positive width at the first pin.
-/
namespace SPR.N9.LinePrice.Data
noncomputable section
variable (D : Data)

/-- At an interior zero of U, the sign needed for the auxiliary quadratic
follows from the cut itself. -/
theorem charge_at {t : ℝ} (ht : D.τ < t) (hx : t < D.x) (hu : D.U t = 0) :
    D.E t * D.L t ≤ -D.X t * D.A t ^ 2 := by
  obtain ⟨Q⟩ := D.reduce
  have hr : D.R t = 0 := by rw [R, hu, zero_mul]
  have hb : 0 < Q.B t := by
    have hv : D.V t < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr hx)
    have he : D.V t * Q.B t < 0 := by
      rw [← Q.cut, hr, zero_sub]
      exact neg_neg_of_pos (D.wide t ht.le)
    exact pos_of_mul_neg_right he hv.le
  have hj := mul_nonneg (sq_nonneg (D.V t)) (Q.nonnegative ht hx hb)
  rw [← Q.left, residual, hr] at hj
  linarith only [hj]

theorem initial_square :
    D.E D.τ * D.L D.τ = D.X D.τ * D.A D.τ ^ 2 := by
  have hs : D.U D.τ ^ 2 * D.L D.τ = D.X D.τ * D.E D.τ := by
    simpa [U, sub_eq_zero] using D.spec D.τ
  have hr := D.at_start
  unfold R at hr
  apply mul_left_cancel₀ (D.wide _ le_rfl).ne'
  rw [← mul_assoc, ← sq, ← hr, mul_pow, mul_right_comm,
    hs, hr]
  ring

/-- A strict inequality in the common weak block and one residual only. -/
theorem interior {t : ℝ} (ht : D.τ < t) (hx : t < D.x) (hu : D.U t = 0)
    (hX : 0 < D.X D.τ) (hn : D.X t < 0) (he : D.E D.τ ≤ D.E t) :
    D.X D.τ * D.L t < -D.X t * D.L D.τ := by
  have ht' := D.τp.trans_lt ht
  have h₀ : D.A D.τ < D.A t := by
    unfold A
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right ht _) D.up) _
  have h₁ : D.A t < 0 := by
    rw [D.line]
    exact mul_neg_of_pos_of_neg D.up (sub_neg.mpr (hx.trans D.right))
  have hs : D.A t ^ 2 < D.A D.τ ^ 2 := by
    linarith only [mul_pos_of_neg_of_neg (sub_neg.mpr h₀) (add_neg (h₀.trans h₁) h₁)]
  have hy := (mul_le_mul_of_nonneg_right he (D.ray t ht')).trans (D.charge_at ht hx hu)
  have hz := hy.trans_lt (mul_lt_mul_of_pos_left hs (neg_pos.mpr hn))
  apply lt_of_mul_lt_mul_left _ (D.wide _ le_rfl).le
  rw [mul_left_comm, mul_left_comm (D.E D.τ) (-D.X t), D.initial_square,
    mul_left_comm (-D.X t)]
  exact mul_lt_mul_of_pos_left hz hX

end
end SPR.N9.LinePrice.Data
