import SPR.N9.ThirdCost.Physical

/-!
# Sixth reading without moving the observed position to the next root

The same multiplier occurs at the first and sixth pins. Each of
its three factors increases, strictly, even for equal leading gains.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
variable (D : Frame)

private theorem rise {u x y z : ℝ} (hu : u < x) (hx : x < y) (hy : y < z) :
    0 < (z - u) / (y - u) ∧ (z - u) / (y - u) < (z - x) / (y - x) := by
  have h₁ := sub_pos.mpr (hu.trans hx)
  refine ⟨div_pos (sub_pos.mpr (hu.trans (hx.trans hy))) h₁,?_⟩
  rw [div_lt_div_iff₀ h₁ (sub_pos.mpr hx)]
  linarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hy)]

theorem bundle_grows : D.bundle D.τ < D.bundle D.x := by
  have hu := rise D.τx D.xj' (D.jδ.trans D.δl)
  have hv := rise D.τx D.xν' (D.νδ.trans D.δn)
  have hw := rise D.τx D.xβ D.βk
  exact mul_lt_mul (mul_lt_mul hu.2 hv.2.le hv.1 (hu.1.trans hu.2).le) hw.2.le hw.1
    (mul_pos (hu.1.trans hu.2) (hv.1.trans hv.2)).le

def sideRatio := (D.x - D.r) * (D.x - D.s) / ((D.x - D.c) * (D.x - D.η))

theorem side_pos : 0 < D.sideRatio :=
  div_pos (mul_pos (sub_pos.mpr (D.rs'.trans D.sx')) (sub_pos.mpr D.sx'))
    (mul_pos (sub_pos.mpr (D.cs.trans D.sx')) (sub_pos.mpr (D.ηb.trans D.bx)))

theorem sixth_increase :
    D.sideRatio * ((D.τ - D.α) / D.τ) < D.orderCost D.x := by
  have hp := D.αp.trans D.ατ
  have hx := hp.trans D.τx
  have hf : (D.τ - D.α) / D.τ < (D.x - D.α) / D.x := by
    rw [div_lt_div_iff₀ hp hx]
    linarith only [mul_pos D.αp (sub_pos.mpr D.τx)]
  refine (mul_lt_mul_of_pos_left hf D.side_pos).trans_eq ?_
  unfold orderCost oddEntry sideRatio
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def feeUnit := (D.τ - D.α) / D.τ * D.bundle D.τ

theorem feeUnit_pos : 0 < D.feeUnit :=
  mul_pos (div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ)) D.bundle_pos

theorem side_paid : D.sideRatio * D.feeUnit < D.orderCost D.x * D.bundle D.x := by
  rw [feeUnit,← mul_assoc]
  exact mul_lt_mul D.sixth_increase D.bundle_grows.le D.bundle_pos D.x_cost.le

theorem initial_unit :
    D.initial * (D.h - D.τ) * D.bundle D.τ =
      D.mass * (D.i - D.τ) * (D.h - D.τ) * D.feeUnit := by
  unfold initial feeUnit
  ring

end
end SPR.N9.Twelve.Frame
