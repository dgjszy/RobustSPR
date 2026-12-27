import SPR.N8.Tail56.Loss
import SPR.N8.Tail56.Expansion

/-!
# An exact product upper bound for the deficit
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem budget :
    deficit B * R.Y ≤ rate B.τ I.β B.v * rate 0 R.f B.v * rate B.τ R.g B.v := by
  have h₁ := sub_pos.mpr I.bv
  have h₂ := sub_pos.mpr R.fv
  have h₃ := sub_pos.mpr R.gv
  have h₄ := B.vpos
  have h₅ := R.Lpos
  have h₆ := sub_pos.mpr B.τv
  have h₇ := R.yPos
  rw [← le_div_iff₀ h₇]
  unfold deficit rate
  simp only [sub_zero]
  refine max_le (by positivity) ?_
  have hq : (B.v^2-B.L.p)*I.ζ ≤ B.v^2 := by
    linarith only [mul_le_mul_of_nonneg_left I.z1 (sq_nonneg B.v),mul_pos B.L.pp I.zp]
  field_simp
  apply le_of_mul_le_mul_left _ I.zp
  linarith only [congrArg (fun t => B.v^2*t) R.normalize,
    mul_le_mul_of_nonneg_right hq (show 0 ≤
      (B.v-I.β)*(B.v-R.f)*(B.v-R.g)*R.Y by positivity)]

end
end SPR.N8.Tail56
