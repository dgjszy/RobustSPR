import SPR.N9.TailQuad.Cost

/-!
# Pay the first three squared factors with room for the last true pair
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

theorem earlier {t z : ℝ} (h : t < z) (hz : z < M.seven.t) : M.cost t < M.cost z :=
  step_left M.order_pq h hz

/-- The final gap is kept separately, even if the high width coefficients vanish. -/
theorem Tail.price {M : Layout} {L : ℝ[X]} (h : M.Tail L) :
    growth M.seven.t M.sevenH.t L + M.cost M.six.t + M.cost (M.D.z false false 3) <
    M.cost (M.D.w 4) + M.cost (M.D.z true true 2) + M.cost (M.D.z true true 3) := by
  have ha := M.order_ab.trans (M.order_by.trans M.order_yp)
  have hb := M.order_by.trans M.order_yp
  have hk := M.seven.after false false 2 (by decide) (by decide)
  have hx := (M.ok.upper false false (by decide : (1 : Fin 4) < 2)).trans hk
  have h₁ := M.earlier (M.low.left 2 (by decide) (by decide)) ha
  have h₂ := M.earlier ((M.ok.bands true true false true 0 1 (by decide)).trans
    (M.high.after false true 1 (by decide) (by decide))) hb
  have h₃ := M.earlier (M.ok.bands true true false false 1 2 (by decide)) hk
  have h₄ := M.earlier (M.six.left 6 (by decide) (by decide)) M.order_yp
  have h₅ : M.cost (M.D.w 8) < 0 :=
    step_neg M.order_pq (M.sevenH.right 8 (by decide) (by decide))
  have h₆ := M.earlier (M.ok.zpos false false 0) ((M.ok.upper false false
    (by decide : (0 : Fin 4) < 1)).trans hx)
  have h₇ := M.earlier (M.ok.zpos false false 1) hx
  have ht := h.total
  unfold Hcost Xcost Fcost at ht
  linarith only [ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,M.earlier M.low.pos ha,M.earlier M.high.pos hb]

theorem Tail.short {M : Layout} {L : ℝ[X]} (h : M.Tail L) :
    growth M.seven.t M.sevenH.t L < M.cost (M.D.w 4) := by
  have h₁ := M.earlier ((M.ok.bands true true false true 2 3 (by decide)).trans
    (M.six.after false true 3 (by decide) (by decide))) M.order_yp
  have h₂ : M.cost (M.D.z true true 3) < M.cost (M.D.z false false 3) :=
    step_middle (M.seven.before false false 3 (by decide) (by decide))
      (M.ok.bands false false true true 3 3 (by decide))
      (M.sevenH.after true true 3 (by decide) (by decide))
  linarith only [h.price,h₁,h₂]

end
end SPR.N9.FreePin.Layout
