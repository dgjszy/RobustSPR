import SPR.N8.Five.Low
import SPR.N8.Five.Strict
import SPR.N8.Five.Shift

/-!
# Reading the three strict factor bounds without divisions
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem origin_bound (hq : B.y * I.Ω ≤ B.L.p) :
    R.f * (B.v + R.Y) < B.u * B.v := by
  have h := (R.bounds hq).2.2
  unfold front at h
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr R.fu) B.vpos) R.yPos] at h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  linarith only [h]

include R

theorem move_bound (hq : B.y * I.Ω ≤ B.L.p) :
    (I.Ω - B.v) * (I.β - B.τ) < (B.u - I.β) * (B.v - B.τ) := by
  have h := (R.bounds hq).2.1
  unfold mid at h
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr I.bu)) R.yPos] at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right R.yLe (sub_pos.mpr I.tb).le)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  linarith only [h]

theorem span_bound (hq : B.y * I.Ω ≤ B.L.p) :
    2 * ((B.y - B.v) + (B.v - B.u)) < B.v := by
  have h := (R.bounds hq).1
  unfold ell at h
  rw [div_lt_div_iff₀ (mul_pos R.Lpos B.upos) R.yPos] at h
  have he : (B.L.p-B.u*B.v)*R.Y < B.u*B.L.val B.v := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
    unfold Twin.Pair.val Twin.quad at h ⊢
    linarith only [h]
  apply lt_of_mul_lt_mul_left _ (mul_pos B.vpos R.yPos).le
  linarith only [mul_lt_mul_of_pos_left he I.zp,mul_lt_mul_of_pos_left R.small B.upos,
    mul_lt_mul_of_pos_right (large hq) R.yPos]

theorem moved (hq : B.y * I.Ω ≤ B.L.p) :
    B.v * I.β < B.y * B.τ ∧ B.u * B.v < B.x * I.β :=
  I.shift (R.move_bound hq) (R.span_bound hq)

end Coordinates

end
end SPR.N8.Five
