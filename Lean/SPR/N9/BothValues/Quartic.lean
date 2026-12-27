import SPR.N9.BothValues.Cancel

/-!
# Exact first-order remainders for positive quartics
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


open SPR.N8.Middle

/-- Loss in the normalized value is bounded by the degree deficit at v. -/
theorem first_order {p : ℝ[X]} (hw : Width p) {v k : ℝ} (hv : 0 < v) (hk : v < k) :
    (k - 4*(k-v))*k^3*p.eval v + v*(k-v)*k^3*p.derivative.eval v ≤ v^4*p.eval k := by
  have hd := hw.degree
  have he := p.natDegree_derivative_le
  rw [eval_eq_sum_range' (show p.natDegree < 5 by omega),
    eval_eq_sum_range' (show p.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show p.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have hp := hv.trans hk
  have h₀ := hw.coeff 0
  have h₁ := hw.coeff 1
  have h₂ := hw.coeff 2
  have h : 0 ≤ (k-v)^2 * (p.coeff 0*(3*k^2+2*k*v+v^2) +
      p.coeff 1*v*k*(2*k+v) + p.coeff 2*v^2*k^2) := by positivity
  linarith only [h]

def loss := 4*Z C-W C

theorem loss_le : loss C ≤ 4*Z C :=
  sub_le_self _ ((source C).good.slope_nonneg C.zero_v)

theorem loss_pos : 0 ≤ loss C := by
  have hw : Width (E C) := (source C).good
  have hd := hw.degree
  have he := (E C).natDegree_derivative_le
  have hv := C.zero_v
  change 0 ≤ 4*(1/C.v)-slope (E C) C.v
  rw [sub_nonneg,SPR.N8.Middle.slope,div_le_iff₀ (hw.pos _ hv)]
  field_simp
  rw [eval_eq_sum_range' (show (E C).derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show (E C).natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  linarith only [hw.coeff 0,mul_nonneg (hw.coeff 1) hv.le,
    mul_nonneg (hw.coeff 2) (sq_nonneg C.v),mul_nonneg (hw.coeff 3) (pow_pos hv 3).le]

def unit := drop C C.k

theorem unit_pos : 0 < unit C := drop_pos C (vk C)

theorem shifted_width :
    (unit C - loss C) * unit C ^ 3 * (E C).eval C.v ≤ D C ^ 4 * (E C).eval C.k := by
  have hw : Width (E C) := (source C).good
  have hv := C.zero_v
  have hk := sub_pos.mpr (vk C)
  have hp := hw.pos _ hv
  have he : W C = (E C).derivative.eval C.v / (E C).eval C.v := rfl
  rw [unit,loss,he,drop_eq C (vk C),D,TwoPrices.right,Z]
  field_simp
  linarith only [first_order hw hv (vk C)]

end
end SPR.N9.BothValues
