import SPR.N9.Plane.Product

/-!
# The cubic price is a lower bound for the true positive ratio
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def ω := P.debt P.q / P.debt P.p

theorem debt_pos {x : ℝ} (hx : 0 < x) : 0 < P.debt x := by
  have h₀ := P.ratio_pos le_rfl hx
  have h₁ := P.ratio_pos P.bp.le hx
  rw [P.expand hx]
  exact add_pos (add_pos (add_pos (sub_pos.mpr (P.r1.trans P.kappa)) (mul_pos P.kap h₀))
    (mul_pos (sub_pos.mpr (P.b1.trans P.kappa)) (mul_pos h₀ h₁)))
    (mul_pos (sub_pos.mpr (P.h1.trans P.kappa)) (P.parts_pos hx))

theorem decrease : P.debt P.q < P.debt P.p := by
  have h₀ := P.ratio_gt le_rfl zero_lt_one
  have h₁ := mul_lt_mul h₀ (P.ratio_gt P.bp.le P.b1).le (P.ratio_pos P.bp.le P.qp)
    (P.ratio_pos le_rfl P.pp).le
  have h₂ : P.parts P.q < P.parts P.p := mul_lt_mul h₁ (P.ratio_gt P.hp.le P.h1).le
    (P.ratio_pos P.hp.le P.qp) (mul_pos (P.ratio_pos le_rfl P.pp) (P.ratio_pos P.bp.le P.pp)).le
  rw [P.expand P.qp,P.expand P.pp]
  exact add_lt_add (add_lt_add (add_lt_add_right (mul_lt_mul_of_pos_left h₀ P.kap) _)
    (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr (P.b1.trans P.kappa))))
    (mul_lt_mul_of_pos_left h₂ (sub_pos.mpr (P.h1.trans P.kappa)))

theorem wp : 0 < P.ω := div_pos (P.debt_pos P.qp) (P.debt_pos P.pp)
theorem w1 : P.ω < 1 := (div_lt_one (P.debt_pos P.pp)).mpr P.decrease

theorem cubic : P.parts P.q / P.parts P.p ≤ P.ω := by
  rw [ω,div_le_div_iff₀ (P.parts_pos P.pp) (P.debt_pos P.pp),P.expand P.pp,P.expand P.qp]
  have h₀ := P.ratio_gt le_rfl zero_lt_one
  have hb := P.ratio_gt P.bp.le P.b1
  have hh := P.ratio_gt P.hp.le P.h1
  have h₁ := mul_lt_mul hb hh.le (P.ratio_pos P.hp.le P.qp) (P.ratio_pos P.bp.le P.pp).le
  have h₂ : P.parts P.q < P.parts P.p := by
    unfold parts
    rw [mul_assoc,mul_assoc (P.ratio 0 P.p)]
    exact mul_lt_mul h₀ h₁.le (mul_pos (P.ratio_pos P.bp.le P.qp) (P.ratio_pos P.hp.le P.qp))
      (P.ratio_pos le_rfl P.pp).le
  have g₀ := mul_lt_mul_of_pos_left h₂ (sub_pos.mpr (P.r1.trans P.kappa))
  have f := mul_pos (P.ratio_pos le_rfl P.pp) (P.ratio_pos le_rfl P.qp)
  have g₁ := mul_lt_mul_of_pos_left h₁ (mul_pos P.kap f)
  have g₂ := mul_lt_mul_of_pos_left hh (mul_pos (mul_pos (sub_pos.mpr (P.b1.trans P.kappa)) f)
    (mul_pos (P.ratio_pos P.bp.le P.pp) (P.ratio_pos P.bp.le P.qp)))
  unfold parts at *
  linarith only [g₀,g₁,g₂]

end Data

end
end SPR.N9.Plane
