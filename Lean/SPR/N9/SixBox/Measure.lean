import SPR.N9.SixBox.Basics

/-!
# Monotone payment at the upper endpoint including c equal to one
-/
namespace SPR.N9.SixBox
noncomputable section

theorem falls {b c D k : ℝ} (hb : 0 ≤ b) (hc : b ≤ c) (hu : c ≤ 1)
    (hd : D < 1) (hk : 0 ≤ k) :
    (1 - c) * k / (1 - D * c) ≤ (1 - b) * k / (1 - D * b) := by
  have e {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : 0 < 1 - D * x := by
    rcases hx.eq_or_lt with h₁|h₁
    · rw [← h₁,mul_zero,sub_zero]
      exact one_pos
    exact sub_pos.mpr ((mul_lt_of_lt_one_left h₁ hd).trans_le h)
  rw [div_le_div_iff₀ (e (hb.trans hc) hu) (e hb (hc.trans hu))]
  linarith only [mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hc)) (sub_nonneg.mpr hd.le)]

namespace Point
variable (P : Point)
theorem y_id :
    P.Y = (1 - P.b) * P.D / (1 - P.D * P.b) +
      (1 - P.b) * P.k / (1 - P.B * P.b) := by
  have h := P.zp
  have e : P.Y = (1 - P.b) * (1 / P.Z) - 1 := by
    rw [Y,s]
    field_simp
    ring
  rw [e,Z,width,one_div_one_div,mul_add,mul_add,mul_one_div,
    div_self (sub_pos.mpr P.a1).ne']
  ring

theorem y_bound {c : ℝ} (h : P.b ≤ c) (u : c ≤ 1) :
    (1 - c) * P.D / (1 - P.D * c) + (1 - c) * P.k / (1 - P.B * c) ≤ P.Y := by
  rw [P.y_id]
  exact add_le_add (falls P.ap.le h u P.d1 P.dp.le) (falls P.ap.le h u P.b1 P.kp.le)

theorem s_bound {c : ℝ} (h : P.b ≤ c) :
    P.s ≤ c + (1 - c) / (1 + P.Y) := by
  rw [s,P.z_id]
  have := P.yp
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h) P.yp.le]
end Point

end
end SPR.N9.SixBox
