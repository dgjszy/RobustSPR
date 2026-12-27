import SPR.N9.Test667.Square

/-!
# Correlated numerator and denominator at the same upper endpoint
-/
namespace SPR.N9.Test667
noncomputable section

open SPR.N8.Dyadic LastSeven
variable {D : Panel} {c : Cell}

/-- Raising both occurrences of U together, also when the limiting s is one. -/
theorem fraction {s i u e m x y v : ℝ}
    (hs : 0 < s) (hi : s ≤ i) (hu : 0 ≤ x) (hx : x ≤ u)
    (he : u ≤ e) (hm : 0 ≤ m) (hy : m*u ≤ y) (hv : v ≤ m*e)
    (ha : 0 < 1-s+s*y) (hb : 0 < 1-i+i*v) (ht : s ≤ 1) :
    s/(1-s+s*y)*(u-x) ≤ i/(1-i+i*v)*(e-x) := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ ha hb]
  have hp := hs.trans_le hi
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hx),
    mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr he)) (sub_nonneg.mpr ht),
    mul_nonneg (mul_nonneg (mul_nonneg hs.le hp.le) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hv),
    mul_nonneg (mul_nonneg (mul_nonneg hs.le hp.le) (sub_nonneg.mpr (hx.trans he)))
      (sub_nonneg.mpr hy),
    mul_nonneg (mul_nonneg (mul_nonneg hs.le hp.le) (mul_nonneg hm hu)) (sub_nonneg.mpr he)]

theorem surge {i u e m x v : ℝ}
    (hi : D.s ≤ i) (hu : 0 ≤ x) (hx : x ≤ u)
    (he : u ≤ e) (hm : 0 ≤ m) (hy : m*u ≤ D.n*D.U) (hv : v ≤ m*e)
    (hb : 0 < 1-i+i*v) :
    D.surge*(u-x) ≤ (1+2*D.P*i/(1-i+i*v))*(e-x) := by
  have ha : 1-D.s+D.s*(D.n*D.U) = 1-D.Y*D.s := by unfold Panel.Y; ring
  have hf := fraction D.sp hi hu hx he hm hy hv (ha.symm ▸ D.SY) hb D.su.le
  rw [ha] at hf
  rw [D.surge_eq,mul_div_assoc,mul_div_assoc (2*D.P)]
  linarith only [he,mul_le_mul_of_nonneg_left hf D.Pp.le]

end
end SPR.N9.Test667
