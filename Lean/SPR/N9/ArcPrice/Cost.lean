import SPR.N9.TerminalGap.Station

/-!
# A two - gap bound on the contribution of the two early roots
-/
namespace SPR.N9.ArcPrice
noncomputable section

/-- Rational cost, using the smaller distance in the cross term. -/
def fee (B D : ℝ) := (B - D) / (B + 3 * D)

theorem early {B D y : ℝ} (hd : 0 < D) (hb : D < B) (hy : 0 < y) :
    y * (1 / (y + D) - 1 / (y + B)) ≤ fee B D := by
  have he := hd.trans hb
  unfold fee
  field_simp
  linarith only [mul_nonneg (sub_pos.mpr hb).le (sq_nonneg (y - D)),
    mul_nonneg hd.le (sq_nonneg (B - D))]

theorem later {y r z j U : ℝ}
    (hr : 0 < r) (hz : 0 < z) (hj : 0 < j) (hy : r < y) (hu : y < U) :
    (r - z) / (r + z) - 2 * U / (U + j) < (y - z) / (y + z) - 2 * y / (y + j) := by
  have hv := hr.trans hy
  have h₁ : (r - z) / (r + z) < (y - z) / (y + z) := by
    rw [div_lt_div_iff₀ (add_pos hr hz) (add_pos hv hz)]
    linarith only [mul_pos hz (sub_pos.mpr hy)]
  have h₂ : 2 * y / (y + j) < 2 * U / (U + j) := by
    rw [div_lt_div_iff₀ (add_pos hv hj) (add_pos (hv.trans hu) hj)]
    linarith only [mul_pos hj (sub_pos.mpr hu)]
  exact sub_lt_sub h₁ h₂

theorem right {p q j s B U : ℝ} (hs : s < j) (hp : j < p)
    (hb : B < (p - j) * (q - j)) (h : (p - s) * (q - s) < (j - s) ^ 2 + (j - s) * U + B) :
    q - j < U := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hs).le
  linarith only [hb, h, mul_pos (sub_pos.mpr hs) (sub_pos.mpr hp)]

end
end SPR.N9.ArcPrice
