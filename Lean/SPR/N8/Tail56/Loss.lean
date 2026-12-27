import SPR.N8.Five.Strict

/-!
# Controlling the leading ratio when the residual has small constant term
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

/-- Slope lost by comparing the left two values of L/t. -/
def deficit (B : Data) := max 0 ((B.v^2-B.L.p)/(B.v*B.L.val B.v))

theorem dn (B : Data) : 0 ≤ deficit B := le_max_left _ _

include R

theorem ceiling (hs : B.L.m * B.v ≤ B.L.p) : deficit B * B.v ≤ 1 := by
  rw [← le_div_iff₀ B.vpos]
  refine max_le (div_nonneg zero_le_one B.vpos.le) ?_
  rw [div_le_div_iff₀ (mul_pos B.vpos R.Lpos) B.vpos]
  unfold Twin.Pair.val Twin.quad
  linarith only [mul_le_mul_of_nonneg_right hs B.vpos.le]

theorem bottom : 1 - (B.v - B.u) * deficit B ≤ ell (B := B) := by
  have hs : (B.u*B.v-B.L.p)/(B.u*B.L.val B.v) ≤ deficit B := by
    apply le_trans _ (le_max_right _ _)
    rw [div_le_div_iff₀ (mul_pos B.upos R.Lpos) (mul_pos B.vpos R.Lpos)]
    linarith only [mul_pos (mul_pos (sub_pos.mpr B.uv) B.L.pp) R.Lpos]
  apply (sub_le_sub_left (mul_le_mul_of_nonneg_left hs (sub_pos.mpr B.uv).le) 1).trans
  apply le_of_eq
  have := R.Lpos
  have := B.upos
  unfold ell
  field_simp
  unfold Twin.Pair.val Twin.quad
  ring

theorem base (hs : B.L.m * B.v ≤ B.L.p) : B.u / B.v ≤ ell (B := B) := by
  apply le_trans _ (bottom R)
  rw [div_le_iff₀ B.vpos]
  linarith only [mul_le_mul_of_nonneg_left (ceiling R hs) (sub_pos.mpr B.uv).le]

end
end SPR.N8.Tail56
