import SPR.N9.LinePrice.Price

/-!
# The two weak roots pay for three distances on the same chart
-/
namespace SPR.N9.LinePrice.Data
noncomputable section
variable (D : Data)

/-- The line factor is strictly decreasing in absolute value up to x. -/
theorem three {t : ℝ} (ht : D.τ < t) (hx : t < D.x)
    (hz : D.X t = 0) (hl : 0 < D.L t) (he : D.E D.τ ≤ D.E t) :
    (D.a - D.τ) * (D.b - D.τ) * (D.m - D.τ) <
      2 * ((D.a - t) * (D.b - t) * (D.m - t)) := by
  have hh := he.trans (D.price ht hx hz hl)
  rw [← D.at_start] at hh
  have hf (y : ℝ) : D.R y =
      ((D.a - y) * (D.b - y) * (D.m - y)) * (D.u * (D.pivot - y)) := by
    rw [R, D.line, U]
    ring
  have hp := mul_pos (mul_pos (sub_pos.mpr D.τa) (sub_pos.mpr D.τb)) (sub_pos.mpr D.τm)
  have hq := mul_pos D.up (sub_pos.mpr (hx.trans D.right))
  have hd := mul_lt_mul_of_pos_left (sub_lt_sub_left ht D.pivot) D.up
  rw [hf, hf, ← mul_assoc 2] at hh
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hd hp).trans_le hh) hq.le

theorem early {t : ℝ} (ht : D.τ < t) (hx : t < D.x)
    (hz : D.X t = 0) (hl : 0 < D.L t) (he : D.E D.τ ≤ D.E t) :
    (D.a - D.τ) * (D.b - D.τ) < 2 * ((D.a - t) * (D.b - t)) := by
  have hh := D.three ht hx hz hl he
  rw [← mul_assoc 2] at hh
  have hp := mul_pos (sub_pos.mpr D.τa) (sub_pos.mpr D.τb)
  exact lt_of_mul_lt_mul_right
    ((mul_lt_mul_of_pos_left (sub_lt_sub_left ht D.m) hp).trans hh)
    (sub_pos.mpr (hx.trans D.xm)).le

end
end SPR.N9.LinePrice.Data
