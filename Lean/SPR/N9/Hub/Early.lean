import SPR.N9.Hub.Roots
import SPR.N9.Hub.Layout
import SPR.N9.Pivot.Nodes

/-!
# Lower bound for the first of the two comparison chords
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial Bands Ratio Short

namespace Block

variable (B : Block)

theorem early_zero {up : Bool} (p : Pin B.D 2 up) :
    B.S.eval p.t + B.P.eval p.t * B.E.eval p.t = 0 := by
  have h := p.zero true true (by decide) (by decide)
  simp only [S,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at h ⊢
  linarith only [h]

theorem early_pos {up : Bool} (p : Pin B.D 2 up) : 0 < B.S.eval p.t := by
  have hm : B.P.eval p.t < 0 := p.sign false
  exact (neg_pos.mpr (mul_neg_of_neg_of_pos hm (B.valid.pos false _ p.pos))).trans_eq
    (eq_neg_of_add_eq_zero_left (B.early_zero p)).symm

theorem early_min :
    growth B.a B.b B.P ≤ growth B.a B.b B.S := by
  have ha := B.valid.pos false _ B.low.pos
  have hb := B.valid.pos false _ B.high.pos
  have ht := change_nonneg ha (B.valid.monotone false B.low.pos B.shape.ab.le)
  unfold growth
  rw [eq_neg_of_add_eq_zero_left (B.early_zero B.low),
    eq_neg_of_add_eq_zero_left (B.early_zero B.high),change_neg,
    change_mul (B.low.sign false).ne (B.high.sign false).ne ha.ne' hb.ne']
  exact le_add_of_nonneg_right ht

theorem first :
    step B.a B.b 0 + step B.a B.b B.u + step B.a B.b B.v + step B.a B.b B.N +
      (growth B.a B.b (B.D.P true) -
        (step B.a B.b B.c + step B.a B.b B.d + step B.a B.b B.j)) <
        growth B.a B.b B.S := by
  have he := Pair.balance B.low B.high B.valid true true (by decide) (by decide)
  rw [Pair.edge_growth B.low B.high B.valid false true (by decide),
    Pair.edge_growth B.low B.high B.valid true true (by decide)] at he
  have hj := B.shape.bu.trans (B.shape.ud.trans B.shape.dN)
  have hk := B.shape.bu.trans (B.shape.ud.trans (B.shape.dx.trans B.shape.xk))
  have h₁ := step_left B.shape.ab B.α'c B.shape.ca
  have h₂ := step_middle B.aξ B.ξi' B.i'b
  have h₃ := step_right B.shape.ab (hk.trans B.kk') B.k'j
  have h₄ := step_right B.shape.ab (hj.trans B.Nn') B.n'o
  have h₅ := step_right B.shape.ab B.shape.bu (B.shape.ui.trans B.shape.iβ)
  have h₆ := step_right B.shape.ab (B.shape.bu.trans B.shape.uv) B.shape.vd
  linarith! only [he,h₁,h₂,h₃,h₄,h₅,h₆,B.early_min]

end Block

end
end SPR.N9.Hub

