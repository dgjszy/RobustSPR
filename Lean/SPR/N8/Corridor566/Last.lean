import SPR.N8.Corridor566.Odd

/-!
# A single interior point controls the width of the last gap
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

theorem delta :
    D.x-D.v < 3*(D.δ-D.x) := by
  let t := (D.x+2*D.v)/3
  have hv : D.v < t := by unfold t; linarith only [D.vx]
  have hx : t < D.x := by unfold t; linarith only [D.vx]
  have ha := D.Av.trans hv
  have hi := D.ξπ.trans (D.πi.trans (D.iA.trans ha))
  have hb := hx.trans D.xB
  have hp : 0 < D.H t := mul_pos D.Gp (mul_pos (mul_pos_of_neg_of_neg
    (sub_neg.mpr hi) (sub_neg.mpr ha)) (sub_pos.mpr hb))
  have hn : D.H D.δ < 0 := mul_neg_of_pos_of_neg D.Gp
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (hi.trans (hx.trans D.xδ))) (sub_neg.mpr (ha.trans (hx.trans D.xδ))))
      (sub_neg.mpr D.Bδ))
  have hu := V.odd.mono (D.vp.trans hv).le (hx.trans D.xδ).le
  unfold gap at hu
  have h : (t-D.η)*(D.k-t)*(D.n-t) < (D.δ-D.η)*(D.δ-D.k)*(D.δ-D.n) := by
    apply lt_of_mul_lt_mul_left _ D.gp.le
    unfold h₀ at hu
    linarith only [hu, hn, hp]
  have he := D.ηw.trans D.wv
  have h₁ := he.trans hv
  have h₂ := D.xk
  have h₃ := D.kn
  have h₄ := D.nδ
  have h₅ := D.kn.trans D.nδ
  have hw : (t-D.η)*(D.x-t)*(D.x-t) < (D.δ-D.η)*(D.δ-D.x)*(D.δ-D.x) := by
    have hn' := D.xn
    have ht' := D.xδ
    have he' := h₁.trans (hx.trans D.xδ)
    apply lt_trans _ (h.trans _)
    · gcongr
    · gcongr
  by_contra! hδ
  have hl := D.xδ
  have hf : D.δ-D.η ≤ 4*(t-D.η) := by unfold t; linarith only [hδ, he]
  have hg : D.δ-D.x ≤ (D.x-t)/2 := by unfold t; linarith only [hδ]
  have he' := h₁.trans (hx.trans D.xδ)
  apply hw.not_ge
  calc
    _ ≤ 4*(t-D.η)*((D.x-t)/2)*((D.x-t)/2) := by gcongr
    _ = _ := by ring

end Scene.Valid

end
end SPR.N8.Corridor566
