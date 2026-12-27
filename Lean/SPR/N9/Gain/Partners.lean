import SPR.N9.Gain.Ratio

/-!
# Preserve the product at the middle root and move back to zero
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain

noncomputable section

variable (L : Layout 5)


theorem pay_lines : L.line L.d * L.pay L.c < L.line L.c * L.pay L.d := by
  have hr := L.ratio_d.2.trans L.ratio_c
  have hs : L.earlyRatio L.d * L.cost L.c < L.earlyRatio L.c * L.cost L.d :=
    (mul_lt_mul_of_pos_left L.cost_lt L.ratio_d.1).trans (mul_lt_mul_of_pos_right hr L.cost_d)
  apply (mul_lt_mul_iff_left₀ (mul_pos L.cost_c L.cost_d)).mp
  calc
    _ = L.A * (L.earlyRatio L.d * L.cost L.c) * (L.pay L.c * L.pay L.d) := by
      linear_combination L.pay L.c * L.cost L.c * L.d_read
    _ < L.A * (L.earlyRatio L.c * L.cost L.d) * (L.pay L.c * L.pay L.d) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs L.A_pos) (mul_pos L.pay_c L.pay_d)
    _ = _ := by linear_combination - L.pay L.d * L.cost L.d * L.c_read

theorem crossing :
    Crossing (Gain.pair L.h L.l L.y L.c) (Gain.pair L.γ L.ζ L.y L.c)
      (Gain.pair L.h L.l L.y L.d) (Gain.pair L.γ L.ζ L.y L.d)
      (L.x - L.c) (L.d - L.c) := by
  refine ⟨sub_pos.mpr L.cd,sub_lt_sub_right L.dx _,pair_pos L.dh L.hy L.yl,
    pair_pos L.dγ L.γy L.yζ,drop L.hy L.yl L.cd L.dy₅,drop L.γy L.yζ L.cd L.dy₅,?_⟩
  rw [sub_sub_sub_cancel_right]
  exact (mul_lt_mul_iff_right₀ (L.line_pos L.cp)).mp
    ((mul_lt_mul_of_pos_right L.lines L.pay_c).trans L.pay_lines)

theorem zero_product : L.x * L.y < L.h * L.l := by
  have h := drop L.hy L.yl L.cp L.cy₅
  have hx := L.crossing.left
  have ha : L.x < Gain.pair L.h L.l L.y 0 := by linarith only [hx,h]
  rw [Gain.pair,sub_zero,sub_zero,sub_zero,lt_div_iff₀ L.last.pos] at ha
  exact ha

theorem Ygain :
    ((L.x-L.c) + Real.sqrt ((L.x-L.c)*(L.x-L.d))) ^ 2 < L.pay L.c * (L.x-L.c) := by
  have h := L.crossing.gain
  rw [sub_sub_sub_cancel_right] at h
  rw [pay,div_mul_cancel₀ _ (sub_pos.mpr L.cx₅).ne']
  exact h


end
end SPR.N9.Crown.Layout


