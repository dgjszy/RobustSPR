import SPR.N8.Five.Bounds
import SPR.N8.Five.Ordinary

/-!
# Two comparisons in the original squared-frequency coordinates
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

theorem shift
    (hj : (I.Ω - B.v) * (I.β - B.τ) < (B.u - I.β) * (B.v - B.τ))
    (hs : 2 * ((B.y - B.v) + (B.v - B.u)) < B.v) :
    B.v * I.β < B.y * B.τ ∧ B.u * B.v < B.x * I.β := by
  have ha := sub_pos.mpr B.vy
  have hb := sub_pos.mpr B.vx
  have hr := sub_pos.mpr B.uv
  have hd := sub_pos.mpr I.bu
  have hl := sub_lt_sub_right B.xy B.v
  have hh := Bounds.half hb hr ha hl I.distance
  have hg := Bounds.spread ha hl hr hb I.distance I.span
  refine ⟨?_,?_⟩
  · simpa only [show B.v+(B.y-B.v) = B.y by ring] using Bounds.move hd ha hr hg hj I.tb
      (by ring : B.v-I.β = (B.v-B.u)+(B.u-I.β)) hh hs
  · have hv : 0 < B.u-(B.y-B.v) := by linarith only [hs,B.uv,B.vpos]
    apply lt_of_mul_lt_mul_left _ (add_pos (add_pos ha hb) hr).le
    linarith only [mul_pos (mul_pos hb (add_pos hb hr)) hv,
      mul_le_mul_of_nonneg_left I.distance B.xpos.le]

end Interp

end
end SPR.N8.Five
