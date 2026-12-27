import SPR.N8.Five.Scale

/-!
# The four-factor comparison obtained by dividing the two readings
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def ell := B.L.val B.u*B.v/(B.L.val B.v*B.u)
def mid (z : ℝ) := (B.u-B.τ)*(B.v-z)/((B.v-B.τ)*(B.u-z))
def front := (B.v-R.f)*B.u/((B.u-R.f)*B.v)

theorem firstBound :
    I.ζ * (B.u - B.τ) ^ 2 * B.L.val B.u ≤
      (B.u - I.β) * (B.u - R.f) * (B.u - R.g) * (R.Y + (B.v - B.u)) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (B.uv.trans I.vo))
  have ha := mul_pos (mul_pos (sub_pos.mpr I.bu) (sub_pos.mpr R.fu)) (sub_pos.mpr R.gu)
  linarith only [R.firstNode,mul_le_mul_of_nonneg_left R.atU ha.le]

theorem ratio :
    ell (B := B)*mid (B := B) I.β*R.front*mid (B := B) R.g ≤
      (R.Y + (B.v - B.u)) / R.Y := by
  have h₀ := B.upos
  have h₁ := B.vpos
  have h₂ := sub_pos.mpr B.τv
  have h₃ := sub_pos.mpr I.bu
  have h₄ := sub_pos.mpr R.fu
  have h₅ := sub_pos.mpr R.gu
  have h₆ := R.Lpos
  have h₇ := I.zp
  have h₈ := sub_pos.mpr I.bv
  have h₉ := sub_pos.mpr R.fv
  have h₁₀ := sub_pos.mpr R.gv
  calc
    _ = (I.ζ*(B.u-B.τ)^2*B.L.val B.u/((B.u-I.β)*(B.u-R.f)*(B.u-R.g))) /
        (I.ζ*(B.v-B.τ)^2*B.L.val B.v/((B.v-I.β)*(B.v-R.f)*(B.v-R.g))) := by
      unfold ell mid front
      field_simp
    _ ≤ _ := by
      rw [R.normalize,mul_div_cancel_left₀ _ (by positivity)]
      apply div_le_div_of_nonneg_right _ R.yPos.le
      rw [div_le_iff₀ (by positivity),mul_comm (R.Y+_)]
      exact R.firstBound

end Coordinates

end
end SPR.N8.Five
