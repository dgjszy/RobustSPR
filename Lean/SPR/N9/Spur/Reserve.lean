import SPR.N9.Spur.Lower

/-!
# How much of the second pole estimate remains after paying for the height
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def E (B : Data) := (B.L.p - B.u * B.v) / (B.u * B.L.val B.v)
def G {B : Data} (I : Interp B) := (I.β - B.τ) / ((B.v - B.τ) * (B.u - I.β))

include R in
theorem ell_eq : ell (B := B) = 1 + (B.v - B.u) * E B := by
  have := B.upos
  have := R.Lpos
  unfold ell E
  field_simp
  unfold Twin.Pair.val Twin.quad
  ring

theorem mid_eq : mid (B := B) I.β = 1 + (B.v - B.u) * G I := by
  have := sub_pos.mpr I.bu
  have := sub_pos.mpr B.τv
  unfold mid G
  field_simp
  ring

theorem estimate (hq : B.y * I.Ω ≤ B.L.p) : R.Y * E B + R.Y * G I < 1 := by
  have h := R.combined hq
  rw [R.ell_eq,mid_eq] at h
  have hp := R.yPos
  field_simp at h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  linarith only [h]

theorem consumed (hq : B.y * I.Ω ≤ B.L.p) :
    2 * (B.y - B.v) + (B.v - B.u) < B.u * (R.Y * E B) := by
  have hh := large (I := I) hq
  have ha := sub_pos.mpr B.uv
  have hb := sub_pos.mpr B.vy
  have hw := mul_lt_mul_of_pos_left R.small (add_pos (mul_pos zero_lt_two hb) ha)
  have hu := B.upos
  have hv := R.Lpos
  unfold E
  field_simp
  apply lt_of_mul_lt_mul_left _ (I.gain_pos B.vpos).le
  linarith only [mul_lt_mul_of_pos_right hh R.yPos,hw]

theorem reserve (hq : B.y * I.Ω ≤ B.L.p) :
    B.u * (R.Y * G I) < B.v - 2 * ((B.y - B.v) + (B.v - B.u)) := by
  linarith only [R.consumed hq,mul_lt_mul_of_pos_left (R.estimate hq) B.upos]

include R in
theorem short (hq : B.y * I.Ω ≤ B.L.p) :
    2 * ((B.y - B.v) + (B.v - B.u)) < B.v := by
  have hg : 0 < G I := div_pos (sub_pos.mpr I.tb)
    (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr I.bu))
  linarith only [R.reserve hq,mul_pos B.upos (mul_pos R.yPos hg)]

end Coordinates

end
end SPR.N9.Spur

