import SPR.N9.Horizontal.Initial

/-!
# An upper odd edge bounds the ordinary width in both orientations
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)


theorem cx₅ : L.c < L.x := L.cd.trans (L.dh.trans L.hx)
theorem xy₅ : L.x < L.y := L.xγ.trans L.γy
theorem bx : L.b < L.x := L.bc.trans L.cx₅
theorem by₅ : L.b < L.y := L.bx.trans L.xy₅
theorem vx₅ : L.v < L.x := L.vd.trans (L.dh.trans L.hx)
theorem kx : L.k < L.x := L.kh.trans L.hx
theorem xn : L.x < L.n := L.xγ.trans L.γn
theorem xζ : L.x < L.ζ := L.xn.trans L.nζ
theorem x₀ : 0 < L.x := L.late.pos

theorem odd_price :
    growth L.b L.x L.W <
      step L.b L.x L.u + step L.b L.x L.v + step L.b L.x L.ζ := by
  have h₁ : L.H₀.eval L.b < 0 :=
    L.valid.second true false L.i₀b (L.bv.trans (L.vk.trans L.kk₀))
  have h₂ : 0 < L.H₀.eval L.x :=
    L.valid.third true false (L.k₀h.trans L.hx) (L.xγ.trans L.γn₀)
  have h₃ : 0 < L.H.eval L.b := L.valid.first true true (L.bu.trans L.ui)
  have h₄ : 0 < L.H.eval L.x := L.valid.third true true L.kx L.xn
  have ha : 0 < L.W.eval L.b := L.valid.pos true _ L.high.pos
  have hb : 0 < L.W.eval L.x := L.valid.pos true _ L.x₀
  have h₅ : L.H.eval L.b < L.W.eval L.b := by
    rw [W,Data.W,eval_sub]; exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ h₁)
  have h₆ : L.W.eval L.x < L.H.eval L.x := by
    rw [W,Data.W,eval_sub]; exact sub_lt_self _ h₂
  have he : growth L.b L.x L.W < growth L.b L.x L.H :=
    change_lt ha hb h₃ h₄ ((mul_lt_mul_of_pos_right h₆ h₃).trans (mul_lt_mul_of_pos_left h₅ h₄))
  rw [H,factor_growth (L.valid.z_order true true).injective (L.valid.edge true true)
    (L.valid.root true true) h₃.ne' h₄.ne',Fin.sum_univ_four] at he
  have hs := step_middle L.bu L.ui (L.iv.trans L.vx₅)
  have hk := step_middle L.bv L.vk L.kx
  have hn := step_right L.bx L.xn L.nζ
  have ho := step_neg L.bx (L.xζ.trans L.ζo)
  linarith! only [he,hs,hk,hn,ho]


end
end SPR.N9.Crown.Layout


