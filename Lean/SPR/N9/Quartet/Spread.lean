import SPR.N9.Quartet.Gap
import SPR.N9.Quartet.Remote

/-!
# The cubic error pays the same distance in both comparisons
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

def rate (L : Frame) := (L.m - L.y) / (L.y * (L.m - L.v))
theorem rate_pos (L : Frame) : 0 < rate L :=
  div_pos (sub_pos.mpr L.ym) (mul_pos L.ypos (sub_pos.mpr L.vm))

theorem paid : rate L * (I.W - L.m) < I.W * I.g₀ := by
  have hx := sub_pos.mpr (L.xy.trans L.ym)
  have hy := sub_pos.mpr L.ym
  have hu := sub_pos.mpr (L.uv.trans L.vm)
  have hv := sub_pos.mpr L.vm
  have hh := I.amplitude
  rw [Zed,div_lt_iff₀ (L.late L.vm),A,a,Frame.V,Frame.U] at hh
  have ht := mul_lt_mul_of_pos_right (sub_lt_sub_left I.βu L.m)
    (mul_pos (sub_pos.mpr I.mW) (mul_pos hx hy))
  have ha : I.a L.m * L.V L.m < (L.m - L.x) * L.y * I.W * I.g₀ * L.U L.m := by
    have he : (L.y - L.τ) * (I.W - L.τ) < L.y * I.W :=
      (mul_lt_mul_of_pos_right (sub_lt_self L.y L.τp)
        (sub_pos.mpr (I.τβ.trans I.βW))).trans
        (mul_lt_mul_of_pos_left (sub_lt_self _ L.τp) L.ypos)
    have hr := mul_lt_mul_of_pos_left he
      (mul_pos (mul_pos hx I.gpos) (L.late L.vm))
    unfold a Frame.V Frame.U
    unfold Frame.U at hr
    linarith only [hh,hr]
  rw [rate,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos L.ypos hv)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hu).le
  unfold a Frame.V Frame.U at ha
  linarith only [ha,ht]

end Plot

end
end SPR.N9.Quartet

