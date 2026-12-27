import SPR.N9.Head.Early
import SPR.N9.Shift.Signs

/-!
# Late pair and falling chord on the upper spectrum

At both points the weak quartic is positive. The change in sign of
the lower true axis gives the strict comparison with the physical width.
-/

namespace SPR.N9.Head.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

theorem at_four {up : Bool} (p : Pin L.D 4 up) :
    L.Q.eval p.t = (L.D.P true).eval p.t * L.E.eval p.t := by
  have he := p.zero false false (by decide) (by decide)
  simp only [Q,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at he ⊢
  linarith only [he]

theorem four_pos {up : Bool} (p : Pin L.D 4 up) : 0 < L.Q.eval p.t := by
  rw [L.at_four p]
  exact mul_pos (p.sign true) (L.valid.pos true _ p.pos)

theorem at_two {up : Bool} (p : Pin L.D 2 up) :
    L.Q.eval p.t = -((L.D.P false).eval p.t * L.W.eval p.t) := by
  have he := p.zero true true (by decide) (by decide)
  simp only [Q,W,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at he ⊢
  linarith only [he]

theorem two_pos {up : Bool} (p : Pin L.D 2 up) : 0 < L.Q.eval p.t := by
  rw [L.at_two p]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (p.sign false) (L.valid.pos false _ p.pos))

theorem width_chord :
    growth L.x L.y L.Q < growth L.x L.y (L.D.P true) + growth L.x L.y L.F := by
  have ha := L.valid.second true false
    (L.α₀τ.trans (L.τa.trans (L.ac.trans L.cx))) L.xβ₀
  have hb := L.valid.third true false (L.β₀k.trans L.ky) (L.yd.trans L.dγ₀)
  have hx : 0 < L.F.eval L.x := L.valid.third true true (L.βv.trans L.vx) (L.xy.trans L.yγ)
  have hy : 0 < L.F.eval L.y :=
    L.valid.third true true (L.βv.trans (L.vx.trans L.xy)) L.yγ
  have hp : 0 < L.E.eval L.x := L.valid.pos true _ L.late.pos
  have hq : 0 < L.E.eval L.y := L.valid.pos true _ L.last.pos
  have ex : L.F.eval L.x < L.E.eval L.x := by
    rw [E,Data.W,eval_sub]; exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ ha)
  have ey : L.E.eval L.y < L.F.eval L.y := by
    rw [E,Data.W,eval_sub]; exact sub_lt_self _ hb
  have h₁ : growth L.x L.y L.E < growth L.x L.y L.F :=
    change_lt hp hq hx hy ((mul_lt_mul_of_pos_right ey hx).trans (mul_lt_mul_of_pos_left ex hy))
  have he : growth L.x L.y L.Q = growth L.x L.y (L.D.P true) + growth L.x L.y L.E := by
    rw [growth,L.at_four L.late,L.at_four L.last]
    exact change_mul (L.late.sign true).ne (L.last.sign true).ne hp.ne' hq.ne'
  rw [he]
  exact add_lt_add_right h₁ _

theorem late_log :
    growth L.x L.y L.Q < 2 * (step L.x L.y L.u + step L.x L.y L.v) +
      step L.x L.y L.γ + step L.x L.y L.j := by
  have he := L.late.balance L.last L.valid false false (by decide) (by decide)
  rw [L.late.edge_growth L.last L.valid false false (by decide),
    L.late.edge_growth L.last L.valid true false (by decide),
    L.late.even_growth L.last L.valid] at he
  have h₁ : growth L.x L.y L.F = step L.x L.y L.α + step L.x L.y L.β +
      step L.x L.y L.γ + step L.x L.y L.ζ := by
    exact four_growth (L.valid.upper true true (by decide : (0 : Fin 4) < 1))
      (L.valid.upper true true (by decide : (1 : Fin 4) < 2))
      (L.valid.upper true true (by decide : (2 : Fin 4) < 3))
      (L.valid.deg true true) (L.valid.root _ _ _) (L.valid.root _ _ _)
      (L.valid.root _ _ _) (L.valid.root _ _ _)
      (L.valid.third true true (L.βv.trans L.vx) (L.xy.trans L.yγ)).ne'
      (L.valid.third true true (L.βv.trans (L.vx.trans L.xy)) L.yγ).ne'
  have hux := L.uv.trans L.vx
  have hc := step_left L.xy L.cu hux
  have hα := step_left L.xy (L.αb.trans L.bu) hux
  have hi := step_left L.xy L.iv L.vx
  have hβ := step_left L.xy L.βv L.vx
  have hk := step_middle L.xβ₀ L.β₀k L.ky
  have hd := step_right L.xy L.yd L.dγ₀
  have hζ := step_right L.xy (L.yγ.trans (L.γj.trans L.jζ)) L.ζζ₀
  have hε := step_left L.xy L.εα₀ (L.α₀τ.trans (L.τa.trans (L.ac.trans L.cx)))
  have hn := step_neg L.xy (L.yγ.trans (L.γn₀.trans L.n₀n))
  linarith only [he,h₁,hc,hα,hi,hβ,hk,hd,hζ,hε,hn,L.width_chord]

end
end SPR.N9.Head.Layout

