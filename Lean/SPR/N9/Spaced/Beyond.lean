import SPR.N9.Spaced.Proportion

/-!
# The large inverse gain forces two long distances
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)


theorem beyond (hz : 2 * I.ζ < 1) :
    2 * B.y - B.u < I.Ω - B.v ∧ B.u ≤ B.y - B.v := by
  have hx := I.second.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ I.rp.le) I.zp.le)
  have ho := mul_lt_mul_of_pos_right hz (add_pos (add_pos I.po B.upos) B.vpos)
  refine ⟨by linarith only [ho,hx,I.bp,B.vx],?_⟩
  by_contra! hy
  have h₁ := mul_lt_mul_of_pos_right hz
    (add_pos (add_pos (sq_pos_of_pos B.vpos) (mul_pos B.upos B.vpos)) (sq_pos_of_pos B.upos))
  have h₂ := mul_pos (sub_pos.mpr B.vy) (sub_pos.mpr B.xy)
  have h₃ := pow_lt_pow_left₀ hy (sub_pos.mpr B.vy).le (show (2:ℕ) ≠ 0 by decide)
  linarith only [proportion I hy,h₁,h₂,h₃,mul_lt_mul_of_pos_left B.uv B.upos,sq_pos_of_pos B.vpos]

theorem wide {u v y : ℝ} (hp : 0 < u) (hv : u < v) (hy : u ≤ y - v) :
    u * (v + y) ^ 2 < (2 * y - u) * (y ^ 2 - u * v) := by
  have ha : 0 ≤ y - v - u := by linarith
  have hb := hp.trans hv
  have ht : 0 < v * (v - u) * (2 * v + u) :=
    mul_pos (mul_pos hb (sub_pos.mpr hv)) (add_pos (mul_pos zero_lt_two hb) hp)
  have h : 0 ≤ 2 * (y - v - u) ^ 3 + (4 * u + 6 * v) * (y - v - u) ^ 2+
      (2 * u ^ 2 + 4 * u * v + 6 * v ^ 2) * (y - v - u) := by positivity
  linarith only [ht,h]

end
end SPR.N9.Spaced

