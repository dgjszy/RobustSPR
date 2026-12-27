import SPR.N9.Triangle.Exclusion

/-!
# Returning the obstruction to roots in arbitrary physical units

The common price H is dimensionless. Every gap keeps its scale, even
in the comparison using the minimum of the two available surcharges.
-/

namespace SPR.N9.Triangle

variable {R P η e K H r c s z : ℝ}

/-- Sufficient inputs for the obstruction, in physical coordinates. -/
theorem physical (hp : 0 < R) (hη : R < η) (he : η < e) (he' : e < P)
    (hw : P + R < z) (ho : z + (e - η) ≤ K)
    (hv : P * R ≤ (z - P - R) * (K - P - R))
    (hf : 12 * ((z + (e - η) + min ((z - P) / 2) (z - P - R)) * η) ≤ 17 * H * R * z)
    (hr : 0 < r) (hr' : r < R) (hc : R < c) (hc' : c < P) (hs : P < s) (hz : s < z)
    (h₀ : min 1 H * c * R < r * s)
    (h₂ : H * (c - R) * R * z < (P - R) * s * (R - r))
    (h₃ : z * (2 * P - c - e) * (z - e) < (z - r) * (P - R) * (s - e))
    (h₄ : (K - P - R) * ((z - c) * (z - e)) ≤ (z - r) * (z - s) * (K - e)) : False := by
  have hP := (hp.trans hc).trans hc'
  have hZ := (hP.trans hs).trans hz
  have hC := sub_pos.mpr (hc'.trans (hs.trans hz))
  have hE := sub_pos.mpr (he'.trans (hs.trans hz))
  let g := (z - r) * (z - s) / ((z - c) * (z - e))
  have h : Geometry (R / z) (P / z) (η / z) (e / z) ((K - P - R) / z) g H := by
    refine ⟨div_pos hp hZ,div_lt_div_of_pos_right hη hZ,
      div_lt_div_of_pos_right he hZ,div_lt_div_of_pos_right he' hZ,?_,?_,?_,?_,?_⟩
    · rw [← add_div,div_lt_one hZ]
      exact hw
    · field_simp
      linarith only [ho]
    · field_simp
      linarith only [hv]
    · unfold g
      field_simp
      linarith only [h₄]
    · have hm : min ((1 - P / z) / 2) (1 - P / z - R / z) =
          min ((z - P) / 2) (z - P - R) / z := by
        rw [← min_div_div_right hZ.le]
        congr 1 <;> field_simp
      rw [hm]
      field_simp
      linarith only [hf]
  refine exclusion h (div_pos hr hZ) (div_lt_div_of_pos_right hr' hZ)
    (div_lt_div_of_pos_right hc hZ) (div_lt_div_of_pos_right hc' hZ)
    (div_lt_div_of_pos_right hs hZ) ((div_lt_one hZ).mpr hz) ?_ ?_ ?_ ?_
  · unfold g
    field_simp
  · field_simp
    exact h₀
  · field_simp
    linarith only [h₂]
  · field_simp
    linarith only [h₃]

end SPR.N9.Triangle
