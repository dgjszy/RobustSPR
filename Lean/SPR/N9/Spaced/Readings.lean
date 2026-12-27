import SPR.N9.Spur.Window

/-!
# Three strict readings without dropping the constant charge
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem high {q : ℝ} (hv : 0 < B.v) (h : B.v ^ 2 ≤ q)
    (he : q = B.L.p) : B.L.m * B.v ≤ B.L.p := by
  subst q
  by_cases hm : B.L.m ≤ B.v
  · exact (mul_le_mul_of_nonneg_right hm hv.le).trans (by simpa [sq] using h)
  have hh := B.L.nn (hv.trans (not_le.mp hm)).le
  unfold Twin.Pair.val Twin.quad at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left (not_le.mp hm).le (hv.trans (not_le.mp hm)).le]

include R

theorem readings (h : B.y ^ 2 ≤ B.L.p) :
    (B.L.p - B.u * B.v) * R.Y < B.u * B.L.val B.v ∧
    (I.Ω - B.v) * (I.β - B.τ) < (B.u - I.β) * (B.v - B.τ) ∧
    B.L.p * B.τ ^ 2 * B.x * B.y < (B.u * B.v) ^ 2 * I.β * I.Ω := by
  have hq := (pow_le_pow_left₀ B.vpos.le B.vy.le 2).trans h
  obtain ⟨he,hm,hs⟩ := R.middleOnly (high B.vpos hq rfl) hq
  have hf : R.front < (R.Y + (B.v - B.u)) / R.Y := by
    have hu := mul_lt_mul_of_pos_right he (zero_lt_one.trans (middle I.tb I.bu))
    have hh := zero_lt_one.trans R.frontOne
    have hi := mul_lt_mul_of_pos_right (show 1 < ell (B := B) * mid (B := B) I.β by
      linarith only [hu,middle I.tb I.bu]) hh
    have ht := mul_lt_mul_of_pos_left (middle R.tg R.gu)
      (mul_pos (mul_pos (zero_lt_one.trans he) (zero_lt_one.trans (middle I.tb I.bu))) hh)
    linarith only [R.ratio,hi,ht]
  rw [front,div_lt_div_iff₀ (mul_pos (sub_pos.mpr R.fu) B.vpos) R.yPos] at hf
  have hi : R.f * (B.v + R.Y) < B.u * B.v := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
    linarith only [hf]
  refine ⟨hs,?_,?_⟩
  · rw [mid,div_lt_div_iff₀ (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr I.bu)) R.yPos] at hm
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right R.yLe (sub_pos.mpr I.tb).le)
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
    linarith only [hm]
  · have hp := mul_pos B.upos B.vpos
    have hg := B.τp.trans R.tg
    linarith only [R.datum,mul_le_mul_of_nonneg_left R.product (mul_pos (mul_pos hp R.pf) hg).le,
      mul_lt_mul_of_pos_right hi (mul_pos (mul_pos hp hg) I.po),
      mul_le_mul_of_nonneg_right R.gb (mul_pos (sq_pos_of_pos hp) I.po).le]

end
end SPR.N9.Spaced

