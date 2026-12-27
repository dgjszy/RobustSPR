import SPR.N9.TerminalGap.Station

/-!
# Paying for the slope at the last contact

For the longer interval use D to pay for both early roots. On the
shorter interval the comparison remains valid up to H/2.
-/
namespace SPR.N9.TerminalGap.Roots
noncomputable section
variable {A U q M H D T y : ℝ}

theorem two_fees (R : Roots) (hq : R.j < q) (h : R.Station q A U) (hu : U ≤ 4 / q) :
    A < 1 / (q - R.j) + 2 / (q - R.d) - 2 / (q - R.m) := by
  have hm := R.mj.trans hq
  have hd := R.dm.trans hm
  have ha := left R.pa (R.ab.trans (R.bc.trans (R.cs.trans (R.sd.trans hd))))
  have hb := left (R.pa.trans R.ab) (R.bc.trans (R.cs.trans (R.sd.trans hd)))
  have hc := left (R.cs.trans R.sd) hd
  unfold Station at h
  unfold invAt at h ha hb hc
  simp only [sub_zero, div_eq_mul_inv] at ha hb hc h hu ⊢
  linarith only [h, ha, hb, hc, hu]

theorem long_cut (hm : 0 < M) (hy : 3 * M ≤ y) (hd : 3 * M ≤ D) :
    1 / y + 2 / (y + D) - 2 / (y + M) ≤ 1 / (y + D) := by
  have ht : 0 < D := by linarith only [hd, hm]
  have hp : 0 < y := by linarith only [hy, hm]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ D - 2 * M by linarith),
    mul_le_mul_of_nonneg_right hd hm.le]

theorem short_cut (hm : 0 < M) (ha : 2 * M ≤ H) (hd : H ≤ D) (hy : H ≤ y) :
    1 / y + 2 / (y + D) - 2 / (y + M) ≤ 1 / (y + H / 2) := by
  have hp : 0 < H := by linarith only [ha, hm]
  have ht := hp.trans_le hy
  have h₀ : 1 / y + 2 / (y + H) ≤ 3 / (y + H / 2) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hy hp.le]
  have h₁ := one_div_le_one_div_of_le (by positivity : 0 < y + H) (add_le_add_right hd y)
  have h₂ := one_div_le_one_div_of_le (add_pos ht hm)
    (add_le_add_right (show M ≤ H / 2 by linarith only [ha]) y)
  simp only [div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  linarith only [h₀, h₁, h₂]

theorem slope_test (R : Roots) {t : ℝ} (hq : R.j < q) (he : R.Station q A U)
    (hu : U ≤ 4 / q) (ht : R.d ≤ t) (hj : t ≤ R.j)
    (hm : 2 * (R.j - R.m) ≤ H) (hd : H ≤ R.j - R.d) (hy : H ≤ q - R.j)
    (hc : 3 * (R.j - R.m) ≤ H ∨ R.j - t ≤ H / 2) :
    A < 1 / (q - t) := by
  have ha := R.two_fees hq he hu
  have hp := sub_pos.mpr R.mj
  rcases hc with hc|hc
  · have hb := long_cut hp (hc.trans hy) (hc.trans hd)
    rw [sub_add_sub_cancel, sub_add_sub_cancel] at hb
    exact (ha.trans_le hb).trans_le (one_div_le_one_div_of_le
      (sub_pos.mpr (hj.trans_lt hq)) (sub_le_sub_left ht _))
  · have hb := short_cut hp hm hd hy
    rw [sub_add_sub_cancel, sub_add_sub_cancel] at hb
    exact (ha.trans_le hb).trans_le (one_div_le_one_div_of_le
      (sub_pos.mpr (hj.trans_lt hq)) (by linarith only [hc]))

end
end SPR.N9.TerminalGap.Roots
