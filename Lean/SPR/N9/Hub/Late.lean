import SPR.N9.Hub.Roots
import SPR.N9.Hub.Layout
import SPR.N9.Pivot.Nodes

/-!
# Upper bound for the second comparison chord
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial Bands Ratio Short

namespace Block

variable (B : Block)

theorem late_val {up : Bool} (p : Pin B.D 4 up) :
    B.S.eval p.t = p.t * (B.D.P true).eval p.t * B.W.eval p.t := by
  have h := p.zero false false (by decide) (by decide)
  simp only [S,W,Data.Q,Data.W,eval_add,eval_mul,eval_sub,eval_X] at h ⊢
  linarith only [h]

theorem late_pos {up : Bool} (p : Pin B.D 4 up) : 0 < B.S.eval p.t := by
  rw [B.late_val p]
  exact mul_pos (mul_pos p.pos (p.sign true)) (B.valid.pos true _ p.pos)

theorem odd_gap :
    growth B.x B.y B.S < step B.x B.y 0 + growth B.x B.y (B.D.P true) +
      growth B.x B.y B.H := by
  have ht := B.shape.iv.trans B.shape.vx
  have hx : 0 < B.H.eval B.x := B.valid.third true true
    (B.shape.βv.trans B.shape.vx) (B.shape.xy.trans B.shape.yN)
  have hy : 0 < B.H.eval B.y :=
    B.valid.third true true (B.shape.βv.trans (B.shape.vx.trans B.shape.xy)) B.shape.yN
  have ha : B.H'.eval B.x < 0 := by
    have e₀ := B.ξ'i.trans ht
    have e₂ := B.shape.xy.trans (B.shape.yh.trans B.hN')
    have e₃ := B.shape.xy.trans (B.shape.yn.trans (B.no.trans B.oo'))
    rw [H',B.valid.edge_eval,mul_assoc _ (B.x-B.N')]
    exact mul_neg_of_pos_of_neg (B.valid.top _ _) (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr e₀) (sub_neg.mpr B.xβ'))
      (mul_pos_of_neg_of_neg (sub_neg.mpr e₂) (sub_neg.mpr e₃)))
  have hb : 0 < B.H'.eval B.y :=
    B.valid.third true false (B.β'k.trans B.shape.ky) (B.shape.yh.trans B.hN')
  have hp : 0 < B.W.eval B.x := B.valid.pos true _ B.late.pos
  have hq : 0 < B.W.eval B.y := B.valid.pos true _ B.last.pos
  have ex : B.H.eval B.x < B.W.eval B.x := by
    rw [W,Data.W,eval_sub]; exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ ha)
  have ey : B.W.eval B.y < B.H.eval B.y := by
    rw [W,Data.W,eval_sub]; exact sub_lt_self _ hb
  have h₁ : growth B.x B.y B.W < growth B.x B.y B.H :=
    change_lt hp hq hx hy ((mul_lt_mul_of_pos_right ey hx).trans (mul_lt_mul_of_pos_left ex hy))
  unfold growth
  rw [B.late_val B.late,B.late_val B.last,
    change_mul (mul_pos B.late.pos (B.late.sign true)).ne'
      (mul_pos B.last.pos (B.last.sign true)).ne' hp.ne' hq.ne',
    change_mul B.late.pos.ne' B.last.pos.ne' (B.late.sign true).ne (B.last.sign true).ne,
    step,sub_zero,sub_zero]
  exact add_lt_add_right h₁ _

theorem final_bound :
    growth B.x B.y B.S < step B.x B.y B.r + step B.x B.y B.s + step B.x B.y B.ξ +
      2 * step B.x B.y B.v + step B.x B.y B.l + step B.x B.y B.N + step B.x B.y B.n := by
  have he := Pair.balance B.late B.last B.valid false false (by decide) (by decide)
  rw [Pair.edge_growth B.late B.last B.valid false false (by decide),
    Pair.edge_growth B.late B.last B.valid true false (by decide),
    Pair.even_growth B.late B.last B.valid] at he
  have hi := B.shape.βv.trans B.shape.vx
  have hn := B.shape.xy.trans B.shape.yN
  have hx := B.valid.third true true hi hn
  have hy := B.valid.third true true (hi.trans B.shape.xy) B.shape.yN
  have hg : growth B.x B.y B.H = step B.x B.y B.ξ + step B.x B.y B.β +
      step B.x B.y B.N + step B.x B.y B.o := by
    exact four_growth (B.valid.upper true true (by decide : (0 : Fin 4) < 1))
      (B.valid.upper true true (by decide : (1 : Fin 4) < 2))
      (B.valid.upper true true (by decide : (2 : Fin 4) < 3))
      (B.valid.edge true true) (B.valid.root _ _ _) (B.valid.root _ _ _)
      (B.valid.root _ _ _) (B.valid.root _ _ _) hx.ne' hy.ne'
  have h₁ := step_left B.shape.xy (B.αα'.trans B.α'ξ')
    (B.ξ'i.trans (B.shape.iv.trans B.shape.vx))
  have h₂ := step_middle B.xβ' B.β'k B.shape.ky
  have h₃ := step_right B.shape.xy B.shape.yh B.hN'
  have h₄ := step_right B.shape.xy (B.shape.yn.trans B.no) B.oo'
  have h₅ := step_left B.shape.xy B.shape.iv B.shape.vx
  have h₆ := step_left B.shape.xy B.shape.βv B.shape.vx
  linarith! only [he,hg,h₁,h₂,h₃,h₄,h₅,h₆,B.odd_gap]

end Block

end
end SPR.N9.Hub

