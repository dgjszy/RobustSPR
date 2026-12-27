import SPR.N9.Arc.Square

/-!
# The two initial cuts control the same residual line
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

theorem at_one {up : Bool} (t : Pin L.D 1 up) :
    L.S.eval t.t = -(L.Y.eval t.t * L.E.eval t.t) := by
  have he := t.zero true false (by decide) (by decide)
  simp only [S,Y,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at he ⊢
  linarith only [he]

theorem initial :
    growth L.a L.b L.S < growth L.a L.b L.Y + (step L.a L.b L.α + step L.a L.b L.i +
      step L.a L.b L.k + step L.a L.b L.n) := by
  have ea : 0 < L.E.eval L.a := L.valid.pos false _ L.low.pos
  have eb : 0 < L.E.eval L.b := L.valid.pos false _ L.high.pos
  have ha : -L.F.eval L.a < L.E.eval L.a := by
    rw [E,Data.W,eval_sub]
    linarith only [L.valid.first false true L.aρ]
  have hb : L.E.eval L.b < -L.F.eval L.b := by
    rw [E,Data.W,eval_sub]
    linarith only [L.valid.second false true (L.ρη.trans L.ηb) (L.bc.trans L.cp)]
  have af := neg_pos.mpr (L.valid.second false false (L.ατ.trans L.τa)
    (L.ab.trans (L.bc.trans L.ci)))
  have bf := eb.trans hb
  have hg : growth L.a L.b L.E < growth L.a L.b L.F := by
    rw [growth,growth,← change_neg (L.F.eval L.a) (L.F.eval L.b)]
    exact change_lt ea eb af bf ((mul_lt_mul_of_pos_left ha eb).trans
      (mul_lt_mul_of_pos_right hb ea))
  rw [F,factor_growth (L.valid.z_order false false).injective (L.valid.edge false false)
    (L.valid.root false false) (neg_pos.mp af).ne (neg_pos.mp bf).ne,Fin.sum_univ_four] at hg
  rw [growth,L.at_one L.low,L.at_one L.high,change_neg,
    change_mul (L.low.sign false).ne (L.high.sign false).ne ea.ne' eb.ne']
  exact add_lt_add_right hg _

theorem first_axis :
    growth L.a L.b L.Y < step L.a L.b 0 + step L.a L.b L.d + step L.a L.b L.N +
      step L.a L.b L.z + step L.a L.b L.o := by
  have h := L.low.balance L.high L.valid true false (by decide) (by decide)
  rw [L.low.edge_growth L.high L.valid false true (by decide),
    L.low.edge_growth L.high L.valid true false (by decide),
    L.low.weak_growth L.high L.valid true] at h
  have h₁ := step_middle L.aρ L.ρη L.ηb
  have h₂ := step_right L.ab L.bc L.cp
  have h₃ := step_right L.ab (L.bx.trans L.xB) L.Bγ
  have h₄ := step_right L.ab (L.by₀.trans L.yj) L.jδ
  linarith! only [h,h₁,h₂,h₃,h₄]

namespace Line

variable {L} {q : ℝ[X]} (h : L.Line q)
include h

theorem price :
    step L.a L.b L.τ + step L.a L.b L.y + growth L.a L.b q <
      step L.a L.b 0 + step L.a L.b L.N := by
  have he := h.chord L.τa L.ab L.bx
  have h₁ := step_left L.ab L.ατ L.τa
  have h₂ := step_right L.ab (L.bc.trans L.ci) (L.id₀.trans L.dx)
  have h₃ := step_right L.ab (L.bc.trans L.cd) L.dx
  have h₄ := step_right L.ab (L.bx.trans (L.xB.trans L.Bk)) L.ky
  have h₅ := step_right L.ab (L.by₀.trans (L.yj.trans (L.jδ.trans L.δn))) (L.nz.trans L.zw)
  have h₆ := step_right L.ab (L.by₀.trans (L.yN.trans L.Nz)) L.zw
  have h₇ := step_neg L.ab (L.by₀.trans (L.yw.trans L.wo))
  linarith! only [he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,L.initial,L.first_axis]

end Line

end Layout

end
end SPR.N9.Arc

