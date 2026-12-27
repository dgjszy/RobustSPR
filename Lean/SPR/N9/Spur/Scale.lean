import SPR.N9.Spur.Nodes

/-!
# The scale of the two late roots
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def Y := (R.k - B.v) * (R.n - B.v) / (I.Ω - B.v)

theorem yEq : R.Y * (I.Ω - B.v) = (R.k - B.v) * (R.n - B.v) :=
  div_mul_cancel₀ _ (sub_pos.mpr I.vo).ne'

theorem yLe : I.Ω - B.v ≤ R.Y := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr I.vo)
  rw [R.yEq]
  exact mul_le_mul (sub_le_sub_right R.ok _) (sub_le_sub_right (R.ok.trans R.kn.le) _)
    (sub_pos.mpr I.vo).le (sub_pos.mpr R.vk).le

theorem yPos : 0 < R.Y := (sub_pos.mpr I.vo).trans_le R.yLe

theorem sum : R.k + R.n ≤ I.Ω + B.v + R.Y := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr I.vo)
  linarith only [R.yEq,mul_nonneg (sub_nonneg.mpr R.ok) (sub_nonneg.mpr (R.ok.trans R.kn.le))]

theorem product : R.k * R.n ≤ I.Ω * (B.v + R.Y) := by
  linarith only [R.yEq,mul_le_mul_of_nonneg_left R.sum B.vpos.le]

theorem atU : (R.k - B.u) * (R.n - B.u) ≤ (I.Ω - B.u) * (R.Y + (B.v - B.u)) := by
  linarith only [R.yEq,mul_le_mul_of_nonneg_left R.sum (sub_pos.mpr B.uv).le]

theorem normalize :
    I.gain B.v * (B.v - B.τ) ^ 2 * B.L.val B.v = (B.v - I.β) * (B.v - R.f) * (B.v - R.g) * R.Y := by
  apply mul_left_cancel₀ (sub_pos.mpr I.vo).ne'
  linear_combination R.secondNode - (B.v - I.β) * (B.v - R.f) * (B.v - R.g) * R.yEq

include R

theorem Lpos : 0 < B.L.val B.v := by
  apply pos_of_mul_pos_right _ (mul_pos (I.gain_pos B.vpos) (sq_pos_of_pos (sub_pos.mpr B.τv))).le
  rw [R.normalize]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr I.bv)
    (sub_pos.mpr R.fv)) (sub_pos.mpr R.gv)) R.yPos

end Coordinates


end
end SPR.N9.Spur

