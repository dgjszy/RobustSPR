import SPR.N9.PinCone.Discount

/-!
# A cap independent of the three unused locations

The first term comes from the leading coefficient. Only the second
term uses the ordinary width. The same upper radius pays for both.
-/
namespace SPR.N9.PinCone
noncomputable section
variable {w v s h j t p q Y A k F : ℝ}

theorem cap_aux {z U E N T R M B : ℝ} (hz : 0 < z) (hu : 0 < U) (hT : 0 < T)
    (hk : 0 ≤ k) (hF : 0 ≤ F)
    (hR : 0 ≤ R)
    (ha : z * A ≤ M) (hb : B / T ≤ R) (hd : z / U ≤ N)
    (he : E * T < z * (k * A * T + B * (F / U))) :
    E < k * M + F * R * N := by
  have h₁ := mul_le_mul_of_nonneg_left ha hk
  have h₂ := mul_le_mul hb hd (div_nonneg hz.le hu.le) hR
  have u := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hF)
  rw [mul_assoc F R N]
  apply lt_of_lt_of_le _ u
  rw [← lt_div_iff₀ hT] at he
  refine lt_of_lt_of_eq he ?_
  field_simp

/-- The test uses no derivatives. The parameter Y may be any positive
upper radius for the product. -/
theorem collect (hs : s < w) (hw : w < v) (hv : v < t) (ht : t < j)
    (hh : v < h) (hp : j < p) (hq : j < q) (hk : 0 < k) (hf : 0 < F)
    (hy : 0 < Y) (hc : (p - j) * (q - j) ≤ Y ^ 2)
    (he : A * ((t - w) ^ 2 * (t - v)) <
      ((j - p) * (j - q)) ^ 2 * (k * ((j - w) * (j - v)) ^ 2 * ((t - w) ^ 2 * (t - v)) +
        (h - v) * ((j - w) ^ 2 * (j - v)) * (F / ((p - t) * (q - t)) ^ 2))) :
    A < k * (Y ^ 4 * ((j - s) * (j - v)) ^ 2) +
      (h - v) * F * ((j - v) / (t - v)) ^ 3 * (Y / (Y + (j - t))) ^ 4 := by
  have hvj := hv.trans ht
  have hv' := sub_pos.mpr hvj
  have hv₀ := sub_pos.mpr hv
  have hw' := sub_pos.mpr (hw.trans hvj)
  have hp' := sub_pos.mpr hp
  have hq' := sub_pos.mpr hq
  have hp₀ := sub_pos.mpr (ht.trans hp)
  have hq₀ := sub_pos.mpr (ht.trans hq)
  have h₀ := sub_pos.mpr (hw.trans hv)
  have hx := sub_pos.mpr hh
  have ha : ((p-j)*(q-j))^2 * ((j-w)*(j-v))^2 ≤ Y^4 * ((j-s)*(j-v))^2 := by
    have r := pow_le_pow_left₀ (mul_pos hp' hq').le hc 2
    rw [← pow_mul] at r
    have l := pow_le_pow_left₀ (mul_pos hw' hv').le
      (mul_le_mul_of_nonneg_right (sub_lt_sub_left hs j).le hv'.le) 2
    exact mul_le_mul r l (sq_nonneg _) (by positivity)
  refine cap_aux (by positivity) (by positivity) (by positivity)
    hk.le (by positivity) (by positivity) ha (triple_discount hw hv ht)
    (discount ht hp hq hy hc) ?_
  rwa [show (p-j)*(q-j) = (j-p)*(j-q) by ring,
    show (j-w)^2*(j-v)*((h-v)*F/((p-t)*(q-t))^2) =
      (h-v)*((j-w)^2*(j-v))*(F/((p-t)*(q-t))^2) by ring]

end
end SPR.N9.PinCone
