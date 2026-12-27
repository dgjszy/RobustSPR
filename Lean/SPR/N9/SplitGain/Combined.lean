import SPR.N9.SplitGain.Price
import SPR.N9.SplitGain.Backward

/-!
# The two viable inequalities for both 113 and 123 prefixes
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


theorem sp : 0 < L.s := L.rp.trans L.rs
theorem cost_pos : 0 < L.s + L.r - L.c := by linarith only [L.cs,L.rp]

theorem slope :
    (L.v - L.α) * (L.s * (L.s - L.c)) * (L.u - L.ξ) <
      ((L.ξ - L.r) * (L.v - L.α) - (L.v - L.ξ) * (L.u - L.r)) *
      ((L.u - L.s) * (L.s + L.r - L.c)) := by
  apply backward L.rξ L.ξu L.uv (mul_pos L.sp (sub_pos.mpr L.cs))
    (mul_pos (sub_pos.mpr L.su) L.cost_pos) L.above L.below
  have he := unmix L.su L.uv L.cost_pos L.mixture L.residues.2.2
  linarith only [mul_lt_mul_of_pos_left he L.Y_pos]

theorem distance : (L.u - L.ξ) * (L.v - L.ξ) < (L.ξ - L.r) * (L.ξ - L.α) := by
  have he := (mul_pos (mul_pos (sub_pos.mpr L.αv) (mul_pos L.sp (sub_pos.mpr L.cs)))
    (sub_pos.mpr L.ξu)).trans L.slope
  linarith only [pos_of_mul_pos_left he (mul_pos (sub_pos.mpr L.su) L.cost_pos).le]

theorem relaxed :
    (L.v - (L.a - L.r)) * (L.s * (L.s - L.c)) * (L.u - L.ξ) <
    ((L.ξ - L.r) * (L.v - (L.a - L.r)) - (L.v - L.ξ) * (L.u - L.r)) *
      ((L.u - L.s) * (L.s + L.r - L.c)) := by
  have h₀ := sub_pos.mpr L.αv
  have h₁ := sub_pos.mpr (L.α_floor.trans L.αv)
  apply lt_of_mul_lt_mul_right _ h₀.le
  have hp := mul_pos (mul_pos (sub_pos.mpr L.ξv) (sub_pos.mpr L.ru))
    (mul_pos (sub_pos.mpr L.su) L.cost_pos)
  linarith only [mul_lt_mul_of_pos_right L.slope h₁,
    mul_pos hp (sub_pos.mpr L.α_floor)]

end Frame

end
end SPR.N9.SplitGain

