import SPR.N9.Pane.Profile

/-!
# Bounding the signed Laurent correction without splitting the chart
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

theorem split_fee {w i y : ℝ} (hw : w < 1) :
    1 - (i-w)*y + (i-w)/(1-w) =
    1 + (i-w)/(1-w)*max 0 (1-(1-w)*y) - (i-w)*max 0 (y-1/(1-w)) := by
  have h := sub_pos.mpr hw
  rcases le_total y (1/(1-w)) with e | e
  · have he := (le_div_iff₀ h).mp e
    rw [max_eq_left (sub_nonpos.mpr e),max_eq_right (show 0 ≤ 1-(1-w)*y by linarith only [he])]
    field_simp
    ring
  · have he := (div_le_iff₀ h).mp e
    rw [max_eq_right (sub_nonneg.mpr e),max_eq_left (show 1-(1-w)*y ≤ 0 by linarith only [he])]
    field_simp
    ring

theorem allowance_eq (G : Geometry) :
    allowance G =
    1 + (G.i-G.w)/(1-G.w)*max 0 (1-(1-G.w)*rate G.w G.y)
      - (G.i-G.w)*max 0 (rate G.w G.y-1/(1-G.w)) := by
  rw [← split_fee G.w1,allowance,Geometry.alpha,mul_div_assoc,rate]

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem alpha : Hi r.alpha (allowance G) := by
  have hy : Lo (Cell.loss r.J r.w) (rate G.w G.y) := by
    rw [rate_eq G.yp G.wp]
    exact loss_bound G.Jpos G.J1 G.wp G.w1 h.J h.w
  have hq : Hi r.I ((G.i-G.w)/(1-G.w)) := by
    apply h.I.to (div_pos (sub_pos.mpr G.wi) (sub_pos.mpr G.w1)).le
    rw [div_le_iff₀ (sub_pos.mpr G.w1)]
    linarith only [mul_pos G.wp (sub_pos.mpr G.i1)]
  have pos := hq.mul (hiPart Hi.one ((h.w.comp G.w1.le).mul hy))
  have neg := (h.i.sub h.w G.wi.le).mul
    (loPart hy (Hi.one.div (h.w.comp G.w1.le) (Nat.sub_pos_of_lt h.limW)))
  have he := h.alpha_pos
  rw [allowance_eq] at he ⊢
  exact (Hi.one.add pos).sub neg (sub_pos.mp he).le

theorem rho : Lo r.rho (G.i/G.b) :=
  (Lo.one.to ((one_lt_div G.bp).mpr G.bi).le).best (h.i.div h.B G.bp)

theorem cash : Lo r.cash ((1-G.μ)/G.μ) :=
  (h.cashRoom.comp G.mu1.le).div h.cashRoom h.μp

theorem a : Hi r.a G.a := h.z.comp (G.zb.trans G.b1).le

end Fits
end
end SPR.N9.Pane
