import SPR.N8.Corridor566.Balance

/-!
# The normalized price of contact x
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

omit V in
theorem cost (D : Scene) {t : ℝ} (hs : D.s < t) (hx : t ≤ D.x) :
    (t-D.r)*(t-D.s)*(z t D.h * z t D.k * z t D.j * z t D.δ) < D.before t := by
  have ht := D.sp.trans hs
  have h₁ := z_pos ht.le (hx.trans_lt D.xh)
  have h₂ := z_pos ht.le (hx.trans_lt D.xk)
  have h₃ := z_pos ht.le (hx.trans_lt D.xj)
  have h₄ := z_pos ht.le (hx.trans_lt D.xδ)
  have hr := D.rw.trans (D.ws.trans hs)
  have ha := z_lt ht D.kp D.kY
  have hb := z_lt ht D.jp' (D.jp.trans (D.pB.trans D.Bl))
  have hc := z_lt ht (D.xp.trans D.xδ) D.δO
  have hu := D.advance_gt ht
  have he : z t D.h * z t D.k * z t D.j * z t D.δ < D.late t := by
    have ha' := h₂.trans ha
    have hb' := h₃.trans hb
    have hc' := h₄.trans hc
    unfold late
    gcongr
  rw [before, mul_assoc _ (D.advance t)]
  exact mul_lt_mul_of_pos_left (he.trans (lt_mul_of_one_lt_left (D.late_pos ht.le hx) hu))
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs))

/-- No comparison between the true and weak second even roots is needed. -/
theorem price_x :
    (D.x-D.r)*(D.x-D.s)*(z D.x D.h*z D.x D.δ)*((D.x-D.i)/D.i) <
      D.μ*((D.x-D.c)*(D.x-D.η)*((D.x-D.d)/D.d)*z D.x D.n) := by
  have hh := (mul_lt_mul_of_pos_right (cost D D.sx le_rfl)
    (div_pos (sub_pos.mpr D.ix) D.ip)).trans_eq V.x_balance
  apply lt_of_mul_lt_mul_right _
    (mul_pos (z_pos D.xp.le D.xk) (z_pos D.xp.le D.xj)).le
  convert hh using 1 <;> ac_rfl

end Scene.Valid

end
end SPR.N8.Corridor566
