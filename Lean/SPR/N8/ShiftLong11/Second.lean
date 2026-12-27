import SPR.N8.ShiftLong11.Balance

/-!
# Lower bound for the sixth price before using the pole estimate
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem sixth : R.C / R.δ * ((1 - R.A) * (R.N * R.b 1)) / R.z <
    R.β * (R.N / R.O * (-R.line 1)) := by
  have h₁ : 1 < (R.Y - 1) / (R.k - 1) :=
    (one_lt_div (sub_pos.mpr D.H.k1)).mpr (sub_lt_sub_right D.H.kY _)
  have hb := D.H.bpos one_pos
  have ht : (1 - R.A) * R.b 1 < R.U 1 * R.b 1 * R.H * ((R.Y - 1) / (R.k - 1)) := by
    rw [mul_comm (1 - R.A)]
    have hv := mul_lt_mul_of_pos (lt_mul_of_one_lt_left hb D.ux)
      (sub_lt_sub_left D.H.iA 1) hb D.H.Hp
    exact hv.trans (lt_mul_of_one_lt_right ((mul_pos hb (sub_pos.mpr D.H.A1)).trans hv) h₁)
  have h₂ := mul_lt_mul_of_pos D.H.ratio_odd ht (div_pos D.H.Cp D.H.δp)
    ((mul_pos (sub_pos.mpr D.H.A1) hb).trans ht)
  have h₃ := mul_lt_mul_of_pos_right h₂ (div_pos D.H.Np D.H.zp)
  rw [D.H.atX, Frame.χ]
  have hp := D.H.βp
  convert h₃ using 1
  · ring
  · field_simp

theorem sixth_paid : R.m * R.tA < R.Y - 1 + R.β * (R.N / R.O * (-R.line 1)) := by
  have h₁ := mul_lt_mul_of_pos_left D.H.unit_pay (div_pos D.H.Cp (mul_pos D.H.zp D.H.δp))
  have e : R.C / (R.z * R.δ) * (R.z * (R.k - 1) + (1 - R.A) * (R.N * R.b 1)) =
      R.C / R.δ * (R.k - 1) + R.C / R.δ * ((1 - R.A) * (R.N * R.b 1)) / R.z := by
    have hz := D.H.zp
    have hd := D.H.δp
    field_simp
  rw [e] at h₁
  have h₂ : R.C / R.δ * (R.k - 1) < R.k - 1 := mul_lt_of_lt_one_left (sub_pos.mpr D.H.k1)
    ((div_lt_one D.H.δp).mpr (sub_lt_self R.δ one_pos))
  unfold Frame.tA
  linarith only [h₁, D.sixth, h₂, D.H.kY]

end Tilt

end
end SPR.N8.Tail33
