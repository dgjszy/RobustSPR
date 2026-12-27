import SPR.N8.Tail66.Span
import SPR.N8.Tail66.Distance

/-!
# A squared version of the first displacement comparison
-/

namespace SPR.N8.Tail66

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R

theorem twice (h : B.y ^ 2 ≤ B.L.p) (hz : 1 ≤ 2 * I.ζ) :
    B.v < 2 * I.β ∧ B.y < 2 * B.v ∧ I.β ^ 2 * (B.v ^ 2 + (B.y - B.v) ^ 2) < B.L.p * B.τ ^ 2 := by
  have hs := short R h hz
  have ha := sub_pos.mpr B.vy
  have hb := sub_pos.mpr B.vx
  have hr := sub_pos.mpr B.uv
  have hd := sub_pos.mpr I.bu
  have hl := sub_lt_sub_right B.xy B.v
  have hh := Bounds.half hb hr ha hl I.distance
  have hg := Bounds.spread ha hl hr hb I.distance I.span
  have hi : 2*((B.y-B.v)+(B.v-B.u))*(I.β-B.τ) < (B.y-B.v)*(B.v-I.β) := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [mul_le_mul_of_nonneg_right hg (sub_pos.mpr I.tb).le,
      mul_lt_mul_of_pos_left (readings R h).2.1 ha]
  have he := improved hr ha hs (by linarith only [hh]) hi
  have ht := mul_pos I.bp (add_pos (mul_pos zero_lt_two (sq_pos_of_pos B.vpos)) (sq_pos_of_pos ha))
  have hh' := pow_lt_pow_left₀ he ht.le (show (2:ℕ) ≠ 0 by decide)
  refine ⟨by linarith only [hs,hh,ha],by linarith only [hs,hr,B.vpos],?_⟩
  apply lt_of_mul_lt_mul_left _ (sq_nonneg B.v)
  linarith only [hh',sq_nonneg (I.β*(B.y-B.v)^2),
    mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg B.v) (sq_nonneg B.τ))]

end
end SPR.N8.Tail66
