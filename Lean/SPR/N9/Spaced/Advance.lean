import SPR.N9.Spaced.Reserve
import SPR.N9.Spaced.Improve
import SPR.N9.Spaced.Price

/-!
# A strict square from the lower pole and the same early roots
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)


include R

theorem advance (h : B.y ^ 2 ≤ B.L.p) (hz : 1 ≤ 2 * I.ζ) :
    2 * B.v * I.β + (B.y - B.v) * (B.v - I.β) < 2 * B.y * B.τ := by
  have hs := short R h hz
  have hv := sub_pos.mpr B.uv
  have hy := sub_pos.mpr B.vy
  have hx := sub_pos.mpr B.vx
  have hl := sub_pos.mpr I.bu
  have ht := sub_pos.mpr B.τv
  have h₁ := I.narrow (by linarith only [hs,B.vpos])
  have h₂ := sub_lt_sub_right B.xy B.v
  have h₃ := Distance.spread hy hx hv h₂ (by linarith only [hs,B.vpos])
    I.limit I.span
  have he : B.u * (I.Ω - B.v) * (I.β - B.τ) <
      (B.v - 2 * ((B.y - B.v) + (B.v - B.u))) * (B.v - B.τ) * (B.u - I.β) := by
    have hr := remaining R h hz
    have hh := mul_le_mul_of_nonneg_left R.yLe
      (mul_pos B.upos (sub_pos.mpr I.tb)).le
    unfold G at hr
    field_simp at hr
    linarith only [hr,hh]
  have hw := strengthen B.upos B.uv hy (add_pos hy hv) hs
    (by linarith only [mul_pos hy (add_pos hy hv)]) (by linarith only [hy]) hl
    I.tb (by linarith only [h₁,h₂]) I.bv h₃ he
  linarith only [hw]

theorem ratioLess (h : B.y ^ 2 ≤ B.L.p) (hz : 1 ≤ 2 * I.ζ) :
    4 * B.v ^ 2 * I.β ^ 2 + 4 * B.v * I.β * (B.y - B.v) * (B.v - I.β) < 4 * B.L.p * B.τ ^ 2 := by
  have hg := mul_pos (sub_pos.mpr B.vy) (sub_pos.mpr I.bv)
  have hp := add_pos (mul_pos (mul_pos zero_lt_two B.vpos) I.bp) hg
  have hs := pow_lt_pow_left₀ (advance R h hz) hp.le (show (2:ℕ) ≠ 0 by decide)
  linarith only [hs,sq_nonneg ((B.y - B.v) * (B.v - I.β)),
    mul_le_mul_of_nonneg_right h (sq_nonneg B.τ)]

end
end SPR.N9.Spaced

