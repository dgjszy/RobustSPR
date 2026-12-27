import SPR.N9.Quartet.Weights
import SPR.N9.Quartet.Price

/-!
# The fourth coefficient is charged only once on the initial contact
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)


open SPR.N8.Tail56 (mean)

theorem weighted_shift {a : ℝ} (ha : 0 < a) (hm : a < L.m) :
    a * L.m ^ 3 * L.W.coeff 4 ≤ L.W.eval L.m * (L.m * (1 / (L.m - a)) - 1) := by
  have hx : L.m ^ 4 * L.W.coeff 4 ≤ L.W.eval L.m := by
    linarith only [(L.pieces L.mpos).1,mul_nonneg (pow_pos L.mpos 3).le (L.odd.coeff 3)]
  have hp := sub_pos.mpr hm
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx ha.le,
    mul_nonneg (mul_pos (sq_pos_of_pos ha) (pow_pos L.mpos 3)).le (L.odd.coeff 4)]

theorem allowance :
    L.W.eval L.m * (L.m * Plot.adjustment L - 1) <
      L.m ^ 2 * L.U L.m * (1 + L.W.coeff 4) := by
  have hu := L.weighted_shift L.up (L.uv.trans L.vm)
  have hv := L.weighted_shift L.vpos L.vm
  have hm := L.mpos
  have he := mul_pos (sq_pos_of_pos hm) (L.late L.vm)
  have hh := mul_nonneg (mul_pos (mul_pos (sq_pos_of_pos hm) L.up) L.vpos).le (L.odd.coeff 4)
  have hf : L.m * Plot.adjustment L - 1 =
      (mean L.W L.m - 3) - (L.m * (1 / (L.m - L.u)) - 1) - (L.m * (1 / (L.m - L.v)) - 1) := by
    unfold Plot.adjustment
    rw [mul_sub,mul_div_cancel₀ _ hm.ne']
    ring
  rw [hf]
  unfold U at he ⊢
  linarith only [he,hh,hu,hv,(L.pieces hm).2.2]

end Frame

end
end SPR.N9.Quartet

