import SPR.N9.RatioCost.Factor
import SPR.N9.RatioCost.Earlier
import SPR.N9.RatioCost.Debt

/-!
# Common fourth cost at the actual odd pair
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem cost_reduction :
    0 < fee L.B₀ L.H₀ L.offset L.X₀ L.E₀ L.V ∧
      fee L.B₀ L.H₀ L.offset L.X₀ L.E₀ L.V ≤ L.lowerBill.cost L.V := by
  let c := L.frame.shorten L.rhoXi L.xiPi
  have hr : c.b < L.affine L.η := L.affine_inc L.ρη
  have hi : L.affine L.η < c.p := L.affine_inc (L.ηb.trans L.bξ)
  let w := c.later hr hi
  have hb := (L.rising_Y L.aB).le
  have hh := (L.rising_Y L.aH).le
  have he := w.debt_eq hb L.B1'.le hh L.H1'.le L.V
  change (w.cap hb L.B1'.le hh L.H1'.le).cost L.V =
    fee L.B₀ L.H₀ (L.span / L.a) (L.affine L.ξ)⁻¹ (L.affine L.η)⁻¹ L.V at he
  rw [← L.offset_eq,L.affine_inv,L.affine_inv,inv_inv,inv_inv] at he
  rw [← he]
  exact ⟨RatioCost.Cap.cost_pos _ L.yv.le L.V1.le,
    c.lower hb L.B1'.le hh L.H1'.le L.yv.le L.V1.le hr hi⟩

abbrev feeV := fee L.B₀ L.H₀ L.offset L.X₀ L.E₀ L.V

theorem paidV :
    (L.σ - L.V) * L.feeV * (L.V + L.beta) * (L.V - L.H₀) * (L.V - L.B₀) *
      L.V * L.H.eval L.a <
    (L.V + L.offset) * (L.C₀ - L.V) * (L.V - L.D₀) * (L.V - L.Z₀) ^ 2 *
      (L.X₀ - L.V) * L.H₁.eval L.a := by
  have hv : 0 < L.σ - L.V := sub_pos.mpr L.spread.lower
  have hr := add_pos L.yv (L.offset_pos.trans L.beta_gt)
  have hh := sub_pos.mpr (L.descending L.av L.vh)
  have hb := sub_pos.mpr (L.descending L.av L.vB)
  refine lt_of_le_of_lt ?_ L.movedV
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L.cost_reduction.2 hv.le)
      hr.le) hh.le) hb.le) L.yv.le) L.H₀p.le

end
end SPR.N9.Bend.Fan
