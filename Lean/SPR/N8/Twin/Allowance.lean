import SPR.N8.Twin.Image
import SPR.N8.Twin.Comparison

/-!
# The full cost in physical units

The strict slack in the final inequality will come from the true value
of the even width at k. The scalar cover can be closed.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

namespace Budget

variable (B : Budget)

def cost := (B.K+B.T)*(B.K-B.U)*(B.W-B.K)^2/(B.A+B.K)^4

theorem cost_pos : 0 < B.cost := by
  have ha := add_pos B.ap B.kp
  have hw : 0 < B.W-B.K := by linarith only [B.up,B.tp,B.base]
  exact div_pos (mul_pos (mul_pos B.dp (sub_pos.mpr (B.uv.trans B.vk))) (pow_pos hw 2))
    (pow_pos ha 4)

theorem fixed :
    (2 * B.K + B.T - 2 * B.U - B.V) / (B.A + B.T) ≤
      B.image.s * max 0 (2 - (B.image.x ^ 2 + B.image.p + B.image.v)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) B.image.sp.le)
  change _ ≤ B.scale*(2-(B.X^2+B.U/(B.K+B.T)+B.V/(B.K+B.T)))
  rw [B.sq,scale]
  have := B.dp
  have := B.fp
  field_simp
  linarith

theorem at_d : B.image.d = (B.A + B.K) / (B.A + B.T) := by
  change 1+B.scale-2*B.scale*(B.T/(B.K+B.T)) = _
  have := B.dp
  have := B.fp
  unfold scale
  field_simp
  ring

theorem at_excess : B.image.excess = (B.W - B.K) / (B.A + B.T) := by
  change B.W/(B.A+B.T)-B.scale*(1-B.T/(B.K+B.T)) = _
  have := B.dp
  have := B.fp
  unfold scale
  field_simp
  ring

theorem full :
    (1 - B.image.x ^ 2) * B.image.s ^ 2 * B.image.excess ^ 2*
      (5 / B.image.d ^ 3 + B.image.w / B.image.d ^ 4) / 2 =
        (B.cost * (5 * (B.A + B.K) + B.W) / 2) / (B.A + B.T) := by
  rw [B.at_d,B.at_excess,show 1-B.image.x^2 = (B.K-B.U)/(B.K+B.T) by
    change 1-B.X^2 = _
    rw [B.sq]
    have := B.dp
    field_simp
    ring]
  rw [show B.image.s = (B.K+B.T)/(B.A+B.T) from rfl,
    show B.image.w = B.W/(B.A+B.T) from rfl,cost]
  have := B.dp
  have := B.fp
  have := add_pos B.ap B.kp
  generalize B.K+B.T = D, B.A+B.K = L, B.K-B.U = I, B.A+B.T = F at *
  field_simp

/-- Quantitative separation available for comparing the subleading coefficients. -/
theorem allowance : B.E + B.cost * (5 * (B.A + B.K) + B.W) / 2 ≤ B.A + 2 * B.U + B.V - 2 * B.K := by
  have h := B.image.comparison
  rw [Region.price,B.full,show B.image.e = B.E/(B.A+B.T) from rfl] at h
  have ht := (add_le_add_left B.fixed
    ((B.cost*(5*(B.A+B.K)+B.W)/2)/(B.A+B.T)))
  have hh := (add_le_add_left ht (B.E/(B.A+B.T))).trans h
  rw [← add_div,← add_div,div_le_one B.fp] at hh
  linarith only [hh]

theorem slack : 0 < B.A + 2 * B.U + B.V - 2 * B.K := by
  have h := mul_pos B.cost_pos (add_pos (mul_pos (show (0:ℝ) < 5 by norm_num)
    (add_pos B.ap B.kp)) B.wp)
  linarith only [B.allowance,B.ep,h]

end Budget

end
end SPR.N8.Twin
