import SPR.N9.FreeInterior.Odd

/-!
# The sixth mark and the true third odd root pay for the same secant
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem Φ_discount {x y : ℝ} (hx : C.v < x) (hy : x < y) :
    C.Φ y / (y - C.v) < C.Φ x / (x - C.v) := by
  have ht := C.vpos.trans hx
  have hω := sub_pos.mpr (C.ω_v.trans hx)
  have he := sub_pos.mpr (C.η_v.trans hx)
  have hv := sub_pos.mpr hx
  have h₁ : y / (y - C.ω) < x / (x - C.ω) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr ((C.ω_v.trans hx).trans hy)) hω]
    linarith only [mul_pos C.origin (sub_pos.mpr hy)]
  have h₂ : (y - C.ξ) / (y - C.v) < (x - C.ξ) / (x - C.v) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hx.trans hy)) hv]
    linarith only [mul_pos (sub_pos.mpr C.ξv) (sub_pos.mpr hy)]
  have h₃ := mul_lt_mul h₁ h₂.le
    (div_pos (sub_pos.mpr ((C.ξv.trans hx).trans hy)) (sub_pos.mpr (hx.trans hy)))
    (div_pos ht hω).le
  have h₄ := div_lt_div₀ h₃ (sub_le_sub_right hy.le C.η)
    (mul_pos (div_pos ht hω) (div_pos (sub_pos.mpr (C.ξv.trans hx)) hv)).le he
  convert h₄ using 1 <;> unfold Φ <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

theorem Φ_cross :
    (C.v - C.oddPivot) * (C.k - C.x) <
      (C.k - C.v) * ((C.x - C.i) * C.Φ C.x) - (C.x - C.v) * ((C.k - C.i) * C.Φ C.k) := by
  have he := C.Φ_discount C.vx C.xk
  rw [div_lt_div_iff₀ (sub_pos.mpr C.vk) (sub_pos.mpr C.vx)] at he
  have hh := mul_lt_mul_of_pos_left he (sub_pos.mpr C.iK)
  have hg := mul_lt_mul (sub_lt_sub_right C.xk C.v)
    (C.gapCost_anti C.vx.le C.xk).le (C.gapCost_pos C.vk.le) (sub_pos.mpr C.vk).le
  linarith only [hh,hg,congrArg (fun a => (C.k - C.v) * a) (C.pivot_eq C.vx.le),congrArg (fun a => (C.x - C.v) * a) (C.pivot_eq C.vk.le)]

def lateScale := C.fifthScale * C.normPt C.N
theorem lateScale_pos : 0 < C.lateScale :=
  mul_pos C.fifthScale_pos (C.normPt_pos C.vN)

theorem lateScale_limit {D : ℝ} (hd : 0 ≤ D) (hb : D ≤ C.lateScale) :
    D * (C.oddPivot - C.v) < C.k - C.v := by
  by_cases ha : C.oddPivot ≤ C.v
  · exact (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr ha)).trans_lt (sub_pos.mpr C.vk)
  have h := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (le_of_not_ge ha))
  apply lt_of_le_of_lt h
  have := sub_pos.mpr C.vn
  unfold lateScale normPt lateUnit
  field_simp
  linarith only [C.odd_at_v]


end SPR.N9.FreePin.Layout
end
