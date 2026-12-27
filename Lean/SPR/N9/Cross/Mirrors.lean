import SPR.N9.Cross.Reciprocal

/-!
# The four rational identities for a true reciprocal reading
-/

namespace SPR.N9.Cross

noncomputable section

namespace Mirror

variable {v x z g : ℝ}

theorem axis (hx : 0 < x) (hz : 0 < z) (he : z ≠ x) :
    x⁻¹ / (z⁻¹ - x⁻¹) = z / (x - z) := by
  have h : z⁻¹ - x⁻¹ = (x - z) / (z * x) := by field_simp
  rw [h,div_div_eq_mul_div]
  congr 1
  field_simp

theorem center (hv : 0 < v) (hz : v < z) (he : z < x) :
    (v / (z - v) - v / (x - v)) * (x⁻¹ / (z⁻¹ - x⁻¹) - v / (x - v)) =
      v / (x - v) * (v / (x - v) + 1) := by
  rw [axis (hv.trans (hz.trans he)) (hv.trans hz) he.ne]
  have := sub_pos.mpr hz
  have := sub_pos.mpr he
  have := sub_pos.mpr (hz.trans he)
  field_simp
  ring

theorem pole (hv : 0 < v) (he : v < x) (hg : 0 < g) :
    (v / (x - v) + v / (v - -g)) * (v / (x - v) + x⁻¹ / (x⁻¹ - -g⁻¹)) =
      v / (x - v) * (v / (x - v) + 1) := by
  have hx := hv.trans he
  have := sub_pos.mpr he
  rw [sub_neg_eq_add,sub_neg_eq_add,
    show x⁻¹ / (x⁻¹ + g⁻¹) = g / (x + g) by field_simp; ring]
  field_simp
  ring

theorem transfer (hz : 0 < z) (hv : z < v) (he : v < x) :
    x⁻¹ / (z⁻¹ - x⁻¹) = f (v / (x - v)) (v / (v - z)) := by
  have hu := hz.trans hv
  have ha := sub_pos.mpr hv
  have hb := sub_pos.mpr he
  have hc := sub_pos.mpr (hv.trans he)
  rw [axis (hu.trans he) hz (hv.trans he).ne,f]
  rw [eq_div_iff (by positivity)]
  field_simp
  ring

end Mirror
end
end SPR.N9.Cross

