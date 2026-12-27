import SPR.N9.Spur.Move
import SPR.N9.Spur.Reserve

/-!
# The full quartic width still forces the small-radius side
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R in
theorem moved (hq : B.y * I.Ω ≤ B.L.p) :
    B.v * I.β < B.y * B.τ ∧ B.u * B.v < B.x * I.β := by
  have hs := R.short hq
  have hv := sub_pos.mpr B.uv
  have hy := sub_pos.mpr B.vy
  have hx := sub_pos.mpr B.vx
  have hl := sub_pos.mpr I.bu
  have ht := sub_pos.mpr B.τv
  have h₁ := I.narrow (by linarith only [hs,B.vpos])
  have h₂ := sub_lt_sub_right B.xy B.v
  have h₃ := Distance.spread hy hx hv h₂ (by linarith only [hs,B.vpos])
    I.limit I.span
  have h₄ := Distance.step hy hx hv hs I.limit
  have he : B.u * (I.Ω - B.v) * (I.β - B.τ) <
      (B.v - 2 * ((B.y - B.v) + (B.v - B.u))) * (B.v - B.τ) * (B.u - I.β) := by
    have hr := R.reserve hq
    have hh := mul_le_mul_of_nonneg_left R.yLe
      (mul_pos B.upos (sub_pos.mpr I.tb)).le
    unfold G at hr
    field_simp at hr
    linarith only [hr,hh]
  have hw := Distance.move B.upos B.uv hy (add_pos hy hv) hs (by linarith only [hs,hy])
    (by linarith only [hy]) hl I.tb (by linarith only [h₁,h₂]) I.bv h₃ he
  constructor
  · linarith only [hw]
  linarith only [h₄]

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
end SPR.N9.Spur

