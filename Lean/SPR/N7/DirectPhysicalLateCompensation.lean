import SPR.N7.DirectPhysicalChartAlgebra

/-!
# Residual curvature preserves the strict late-height comparison

The proof clears the positive distance to the last root. The
affine-denominator terms cancel to one positive product, so the
comparison uses the original two distinct late roots throughout.
-/

namespace SPR.N7

/-- Exact cleared comparison for the affine denominator of the residual. -/
theorem directFlat_late_curvature_identity
    (J₀ ρ a A y d f gy gd gf : ℝ)
    (hy : (J₀ - ρ * y) * (y + gy) = y - a)
    (hd : (J₀ - ρ * d) * (d + gd) = d - a)
    (hf : (J₀ - ρ * f) * (f + gf) = f - a) :
    (J₀ - ρ * d) * ((A - gd) * (f - y) + (d - y) * (gf - A)) -
      (J₀ - ρ * y) * (A - gy) * (f - d) =
        ρ * (d - y) * (f - d) * (f + gf - y - A) := by
  linear_combination (f - d) * hy - (f - y) * hd + (d - y) * hf

/-- The original last root incurs a strict residual correction.
The comparison uses the same first and second pole data. -/
theorem directFlat_late_curvature_lt {J₀ ρ a A y d f gy gd gf : ℝ}
    (hρ : 0 < ρ) (hyd : y < d) (hdf : d < f) (hgap : y + A < f + gf)
    (hy : (J₀ - ρ * y) * (y + gy) = y - a)
    (hd : (J₀ - ρ * d) * (d + gd) = d - a)
    (hf : (J₀ - ρ * f) * (f + gf) = f - a) :
    (J₀ - ρ * y) * (A - gy) * ((f - d) / (f - y)) <
      (J₀ - ρ * d) * (A + (d - y) * ((gf - A) / (f - y)) - gd) := by
  have hyf := hyd.trans hdf
  have h := directFlat_late_curvature_identity J₀ ρ a A y d f gy gd gf hy hd hf
  have hm : 0 < ρ * (d - y) * (f - d) * (f + gf - y - A) := by
    have hh : 0 < f + gf - y - A := by linarith only [hgap]
    exact mul_pos (mul_pos (mul_pos hρ (sub_pos.mpr hyd)) (sub_pos.mpr hdf)) hh
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hyf.le)
  field_simp [sub_ne_zero.mpr hyf.ne']
  linarith only [h, hm]

/-- The tilted cubic has a genuine root before the actual last
root. Any such choice retains the exact strict height comparison. -/
theorem directFlat_late_curvature_compensates {J₀ ρ a y d f f' Ay Af' gy gd gf : ℝ}
    (hρ : 0 < ρ) (hyd : y < d) (hdf : d < f) (hdf' : d < f')
    (hJ : 0 < J₀ - ρ * d) (hgap : y + Ay < f + gf)
    (hy : (J₀ - ρ * y) * (y + gy) = y - a)
    (hd : (J₀ - ρ * d) * (d + gd) = d - a)
    (hf : (J₀ - ρ * f) * (f + gf) = f - a) (hAf' : Af' = gd)
    (hchord : (gf - Ay) / (f - y) < (Af' - Ay) / (f' - y)) :
    (J₀ - ρ * y) * (Ay - gy) * ((f - d) / (f - y)) <
      (J₀ - ρ * d) * (Ay - gd) * ((f' - d) / (f' - y)) := by
  refine (directFlat_late_curvature_lt hρ hyd hdf hgap hy hd hf).trans ?_
  have h := mul_lt_mul_of_pos_left hchord (sub_pos.mpr hyd)
  have h' := mul_lt_mul_of_pos_left (sub_lt_sub_right (add_lt_add_left h Ay) gd) hJ
  rw [add_comm _ Ay] at h'
  refine h'.trans_eq ?_
  rw [hAf']
  field_simp [sub_ne_zero.mpr (hyd.trans hdf').ne']
  ring

end SPR.N7
