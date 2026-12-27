import SPR.N9.Origin.Layout

/-!
# The translated early chord uses the first true root as its origin
-/

namespace SPR.N9.Origin

noncomputable section


open Polynomial Bands Ratio Shift

namespace Block

variable (B : Block)


theorem early_zero {up : Bool} (p : Pin B.D 3 up) :
    B.S.eval p.t + B.P.eval p.t * B.E.eval p.t = 0 := by
  have h := p.zero false true (by decide) (by decide)
  simp only [S,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at h ⊢
  linarith only [h]

theorem early_min :
    growth B.a B.b B.P ≤ growth B.a B.b B.S := by
  have ha := B.valid.pos true _ B.low.pos
  have hb := B.valid.pos true _ B.high.pos
  have ht := change_nonneg ha (B.valid.width_mono true B.low.pos B.raw.ab.le)
  unfold growth
  rw [eq_neg_of_add_eq_zero_left (B.early_zero B.low),
    eq_neg_of_add_eq_zero_left (B.early_zero B.high),change_neg,
    change_mul (B.low.sign true).ne (B.high.sign true).ne ha.ne' hb.ne']
  exact le_add_of_nonneg_right ht

theorem first :
    step B.a B.b B.ε + step B.a B.b B.u + step B.a B.b B.v + step B.a B.b B.N <
      growth B.a B.b B.S := by
  have he := B.low.balance B.high B.valid false true (by decide) (by decide)
  rw [B.low.edge_growth B.high B.valid false false (by decide),
    B.low.edge_growth B.high B.valid true true (by decide),B.low.even_growth B.high B.valid] at he
  have hj := B.raw.bu.trans (B.raw.uv.trans (B.raw.vx.trans (B.raw.xy.trans B.raw.yN)))
  have hk := B.raw.bu.trans (B.raw.ud.trans (B.raw.dx.trans B.raw.xk))
  have h₁ := step_left B.raw.ab B.α'c B.raw.ca
  have h₂ := step_middle B.aξ B.ξi' B.i'b
  have h₃ := step_right B.raw.ab (hk.trans B.kk') B.k'j
  have h₄ := step_neg B.raw.ab (hj.trans B.Nn')
  have h₅ := step_right B.raw.ab B.raw.bu (B.raw.ui.trans B.raw.iβ)
  have h₆ := step_right B.raw.ab (B.raw.bu.trans B.raw.uv) B.raw.vd
  linarith! only [he,h₁,h₂,h₃,h₄,h₅,h₆,B.early_min]

end Block

end
end SPR.N9.Origin

