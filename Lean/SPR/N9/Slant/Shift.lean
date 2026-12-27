import SPR.N9.Slant.Local

/-!
# Translation of the same residual at all nodes
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)

def point (z : ℝ) := B.v + F.ξ * z

theorem leftNode : F.point (-F.h) = B.u := by
  unfold point h
  rw [mul_neg,mul_div_cancel₀ _ F.pos.ne']
  ring

theorem rightNode : F.point (1 / F.w) = B.l := by
  have ha := sub_pos.mpr B.vl
  have hb := F.pos
  unfold point w
  field_simp
  ring

theorem node (z : ℝ) : F.point z - F.I.β = F.ξ * (1 + z) := by
  unfold point ξ
  ring

theorem vShift (z : ℝ) : B.V (F.point z) = B.V B.v * F.V z := by
  have hx := sub_pos.mpr B.vx
  have hy := sub_pos.mpr B.vy
  unfold Layout.V point V n x
  field_simp
  ring

theorem tShift (z : ℝ) : B.T (F.point z) = B.T B.v * F.T z := by
  have ha := sub_pos.mpr B.cv
  have hb := sub_pos.mpr B.vd
  have hc := sub_pos.mpr B.vj
  have hv := B.vpos
  unfold Layout.T point T t C k K
  field_simp
  ring

theorem rShift (z : ℝ) : B.R B.L (F.point z) = B.R B.L B.v * F.R₀ z := by
  have hτ := sub_pos.mpr B.τv
  have hl := F.lp
  unfold Layout.R point R₀ s r A
  field_simp
  unfold Twin.Pair.val Twin.quad
  ring

end Axis

end
end SPR.N9.Slant

