import SPR.N8.Five.Consequences

/-!
# The constant of the quadratic residual is strictly below yΩ
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R in
theorem upper (hq : B.y * I.Ω ≤ B.L.p) :
    B.L.p * B.τ ^ 2 * B.x * B.y < (B.u * B.v) ^ 2 * I.β * I.Ω := by
  have hp := mul_pos B.upos B.vpos
  have hg := B.τp.trans R.tg
  have he := mul_le_mul_of_nonneg_left R.product (mul_pos (mul_pos hp R.pf) hg).le
  have hf := mul_lt_mul_of_pos_right (R.origin_bound hq) (mul_pos (mul_pos hp hg) I.po)
  have hh := mul_le_mul_of_nonneg_right R.gb (mul_pos (sq_pos_of_pos hp) I.po).le
  linarith only [R.datum,he,hf,hh]

include R in
theorem lower (hq : B.y * I.Ω ≤ B.L.p) :
    (B.u * B.v) ^ 2 * I.β * I.Ω < B.L.p * B.τ ^ 2 * B.x * B.y := by
  obtain ⟨ha,hb⟩ := R.moved hq
  have he := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ha (mul_pos B.vpos I.bp).le
    (show (2 : ℕ) ≠ 0 by decide)) (mul_pos B.xpos I.po)
  have hf := mul_lt_mul_of_pos_left hb (mul_pos (mul_pos (sq_pos_of_pos B.vpos) I.bp) I.po)
  have hg := mul_le_mul_of_nonneg_right hq
    (mul_pos (mul_pos (sq_pos_of_pos B.τp) B.xpos) B.ypos).le
  have hh := mul_lt_mul_of_pos_right B.uv
    (mul_pos (mul_pos (mul_pos (sq_pos_of_pos B.vpos) B.upos) I.bp) I.po)
  linarith only [he,hf,hg,hh]

include R in
/-- Neither the multiplicities of additional zeros nor the discriminant of
the nonnegative quadratic are prescribed. -/
theorem radius : B.L.p < B.y * I.Ω := by
  by_contra! h
  exact (R.lower h).asymm (R.upper h)

end Coordinates

end
end SPR.N8.Five
