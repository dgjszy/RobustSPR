import SPR.N9.Initial.Scan
import SPR.N9.Initial.Spacings
import SPR.N9.Initial.Quartic

/-!
# The true contact data pay all six excesses
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Scan

open Slant (Axis)

variable {B : Data} (F : Axis B)


open Slant.Axis (sum_p pos_p ν)
open Slant

theorem rates (Z : Front B) (hm : B.L.m < 0) (hd : B.L.p < B.L.m ^ 2) :
    8 ≤ 5 * x F ∧ 3 * x F ≤ (2 * x F - 1) * c F ∧
    a F * (c F + 1) ≤ 2 * c F ∧ s F * (x F + 1) ≤ 2 * x F ∧ 1 ≤ 3 * y F := by
  have hx : x F = B.v / (B.y - B.v) := ratio F (sub_pos.mpr B.vy)
  have hc : c F = B.v / (B.v - B.c) := ratio F (sub_pos.mpr B.cv)
  have ha : a F = B.v / (B.v - B.τ) := ratio F (sub_pos.mpr B.τv)
  have hv := B.vpos
  have ht := sub_pos.mpr B.τv
  have he := sub_pos.mpr B.cv
  have hy := sub_pos.mpr B.vy
  have hl := F.lp
  obtain ⟨h₁,h₂,h₃⟩ := Z.spacings hm hd
  rw [hx,hc,ha,amount,displacement]
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp
    linarith only [h₂]
  · field_simp
    linarith only [h₁]
  · field_simp
    linarith only [Z.tp]
  · field_simp
    linarith only [h₃]
  · field_simp
    linarith only [h₁,B.vy,B.cu]

theorem normalized :
    p F = Axis.p B 1 + 2 * Axis.p B 2 + 3 * Axis.p B 3 + 4 * Axis.p B 4 := by
  rw [p,ν,mul_div_cancel_left₀ _ F.tp.ne']
  linarith only [sum_p B]

theorem pn : 0 ≤ p F := by
  rw [normalized]
  linarith only [pos_p B 1,pos_p B 2,pos_p B 3,pos_p B 4]

theorem bound : 4 * F.D (-F.h) ≤ 4 - p F * (1 - (y F) ^ 4) := by
  have he : F.D (-F.h) = Axis.normalized F.t (-F.h) B :=
    mul_left_cancel₀ (B.dw.pos _ B.vpos).ne' ((F.dp _).symm.trans (F.width _))
  rw [he,normalized,Axis.normalized,show 1 + F.t * (-F.h) = y F by unfold y; ring]
  exact endpoint (sub_pos.mpr F.th').le (pos_p B 1) (pos_p B 2)
    (pos_p B 3) (sum_p B)

end Scan

end
end SPR.N9.Initial

