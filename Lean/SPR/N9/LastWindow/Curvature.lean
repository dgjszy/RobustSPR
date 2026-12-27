import SPR.N9.TerminalGap.Station

/-!
# Uniform control of the residual away from the late pair

The two contacts may be arbitrarily close. Estimate the difference
of relative derivatives first and only then divide by the gap.
-/
namespace SPR.N9.LastWindow
noncomputable section
variable {x y P Q A B k R t : ℝ}

/-- Secant and last derivative in units of their distances from j. -/
theorem secant (hx : 0 < x) (hp : 0 < P)
    (ha : -3 < x * A) (hb : -3 < y * B) (hb' : y * B < 1)
    (hr : P * A ≤ R) (hc : x * R ≤ P) :
    x * y * R * B ≤ 9 * P := by
  have hd : -(3 * P) ≤ x * R := by
    linarith only [mul_lt_mul_of_pos_left ha hp, mul_le_mul_of_nonneg_left hr hx.le]
  rcases le_total 0 (x * R) with h|h
  · linarith only [mul_le_mul_of_nonneg_left hb'.le h, hc, hp]
  · linarith only [mul_le_mul_of_nonpos_left hb.le h, hd]

theorem curvature (hx : 0 < x) (hxy : x < y) (hp : 0 < P) (hk : 0 < k)
    (ha : -3 < x * A) (hb : -3 < y * B) (hb' : y * B < 1)
    (he : Q = P + (y - x) * (P * A + (y - x) * k))
    (hf : P = Q - (y - x) * (Q * B - (y - x) * k))
    (hc : x * Q < y * P)
    (h₀ : B - A < 6 * (y - x) / (x * y)) :
    2 * k * x * y < 15 * P := by
  let R := P * A + (y - x) * k
  have hd := sub_pos.mpr hxy
  have hr : P * A ≤ R := le_add_of_nonneg_right (mul_pos hd hk).le
  have hc' : x * R ≤ P := by
    apply le_of_mul_le_mul_left _ hd
    unfold R
    linear_combination hc - x * he
  have hg := secant hx hp ha hb hb' hr hc'
  have e : R = Q * B - (y - x) * k := by
    apply mul_left_cancel₀ hd.ne'
    unfold R
    linear_combination -he - hf
  have e' : 2 * (y - x) * k = P * (B - A) + (y - x) * R * B := by
    change Q = P + (y - x) * R at he
    rw [he] at e
    unfold R at e ⊢
    linear_combination e
  rw [lt_div_iff₀ (mul_pos hx (hx.trans hxy))] at h₀
  apply lt_of_mul_lt_mul_left _ hd.le
  linear_combination x * y * e' + mul_lt_mul_of_pos_left h₀ hp +
    mul_le_mul_of_nonneg_left hg hd.le

/-- The estimate is uniform on the entire interval from j to p. -/
theorem earlier (hx : 0 < x) (hxy : x < y) (hp : 0 < P) (hk : 0 < k)
    (ha : -3 < x * A) (hc : 2 * k * x * y < 15 * P)
    (ht : 0 ≤ t) (htu : t ≤ x) :
    P - t * (P * A) + t ^ 2 * k < 12 * P := by
  have h₁ : -3 ≤ t * A := by
    rcases le_total 0 A with h|h
    · linarith only [mul_nonneg ht h]
    · exact ha.le.trans (mul_le_mul_of_nonpos_right htu h)
  have h₂ := mul_le_mul htu (htu.trans hxy.le) ht hx.le
  linarith only [hp, hc, mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_right h₂ hk.le]

end
end SPR.N9.LastWindow
