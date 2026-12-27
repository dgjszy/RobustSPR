import SPR.N9.DoubleFour.Square
import SPR.N9.Short.Width
import SPR.N9.DoubleFour.Contact

/-!
# The actual lower-even chord between the two fourth-cell marks
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio Gain DoubleFour

noncomputable section

variable (L : Layout 5)


theorem at_four {up : Bool} (p : Pin L.D 4 up) :
    L.R.eval p.t = (L.D.P false).eval p.t * L.E.eval p.t := by
  have h := p.zero false false (by decide) (by decide)
  simp only [R,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at h ⊢
  linarith only [h]

variable (f : Pin L.D 4 false) (g : Pin L.D 4 true)

theorem df₄ : L.d < f.t := f.left 4 (by decide) (by decide)
theorem gh₄ : g.t < L.h := g.right 5 (by decide) (by decide)
theorem fk₄ : f.t < L.k₀ := f.before true false 1 (by decide) (by decide)
theorem kγ₄ : L.k₀ < L.γ₀ := L.valid.bands true false false false 1 2 (by decide)
theorem γg₄ : L.γ₀ < g.t := g.after false false 2 (by decide) (by decide)
theorem fg₄ : f.t < g.t := (L.fk₄ f).trans (L.kγ₄.trans (L.γg₄ g))
theorem βd₄ : L.β₀ < L.d :=
  L.valid.after false false 1 4 (by decide) (by decide) (by decide) (by decide)

theorem four_upper {up : Bool} (p : Pin L.D 4 up) : 0 < L.F.eval p.t :=
  L.valid.third false true (L.βd.trans (p.left 4 (by decide) (by decide)))
    ((p.right 5 (by decide) (by decide)).trans (L.hx.trans L.xγ))

theorem four_wider :
    growth f.t g.t (L.D.P false) + growth f.t g.t L.F < growth f.t g.t L.R := by
  have hm := L.valid.third false false (L.βd₄.trans (L.df₄ f)) ((L.fk₄ f).trans L.kγ₄)
  have hg := (L.gh₄ g).trans (L.hx.trans (L.xγ.trans (L.γj.trans (L.jζ.trans L.ζζ₀))))
  have hn : (L.D.A false false).eval g.t < 0 := by
    have h₁ := L.γg₄ g
    have h₂ := L.βd₄.trans (L.dγ₀.trans h₁)
    have h₃ := L.α₀α.trans (L.αd.trans (L.dγ₀.trans h₁))
    rw [L.valid.edge_eval]
    exact mul_neg_of_pos_of_neg (L.valid.top _ _)
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₂))
        (sub_pos.mpr h₁)) (sub_neg.mpr hg))
  refine wider (f.sign false).ne (g.sign false).ne (L.valid.pos false _ f.pos)
    (L.four_upper g) ?_ ?_ (L.at_four f) (L.at_four g)
  · rw [Data.W,eval_sub]
    exact sub_lt_self _ hm
  rw [Data.W,eval_sub]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hn)

theorem lower_chord :
    growth f.t g.t L.R = changeLog (L.line f.t) (L.line g.t) +
      2 * (step f.t g.t L.a + step f.t g.t L.b + step f.t g.t L.x + step f.t g.t L.y) :=
  four_square L.lower_eval (L.line_pos f.pos) (L.line_pos g.pos) L.ab
    (L.bd.trans (L.df₄ f)) (L.fg₄ f g) ((L.gh₄ g).trans L.hx) L.xy₅

include f g in
theorem four_endpoint : SPR.N8.Fourth.EndBound L.geometry := by
  have df := L.df₄ f
  have gx := (L.gh₄ g).trans L.hx
  have gy := gx.trans L.xy₅
  have fg := L.fg₄ f g
  have h₁ := f.balance g L.valid false false (by decide) (by decide)
  rw [f.edge_growth g L.valid false false (by decide),
    f.edge_growth g L.valid true false (by decide),f.odd_growth g L.valid] at h₁
  have h₂ := L.four_wider f g
  rw [L.lower_chord f g,F,factor_growth (L.valid.z_order false true).injective
    (L.valid.edge false true) (L.valid.root false true) (L.four_upper f).ne'
    (L.four_upper g).ne',Fin.sum_univ_four] at h₂
  have h₃ : changeLog (L.line f.t) (L.line g.t) + step f.t g.t L.y <
      step f.t g.t L.ζ := by
    rw [line,line,changeLog,sub_self,zero_add]
    exact step_right fg gy L.yζ
  have h₄ := step_left fg (L.valid.bands false false true false 0 0 (by decide))
    (L.i₀b.trans (L.bd.trans df))
  have h₅ := step_left fg L.βd₄ df
  have h₆ := step_middle (L.fk₄ f) L.kγ₄ (L.γg₄ g)
  have h₇ := step_right fg (gy.trans (L.yj.trans (L.jζ.trans L.ζζ₀))) (L.ζ₀o.trans L.oo₀)
  have h₈ := step_left fg (L.ui.trans L.iβ) (L.βd.trans df)
  have h₉ := step_right fg gx L.xγ
  have h₁₀ := step_right fg gx (L.xγ.trans L.γn₀)
  have h₁₁ := step_right fg gy L.yj
  refine endpoint L.geometry (L.ud.trans df) fg gx ?_
  change step f.t g.t 0 + step f.t g.t L.α + step f.t g.t L.c + step f.t g.t L.u <
    2 * step f.t g.t L.a + 2 * step f.t g.t L.b
  linarith! only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]


end
end SPR.N9.Short.Layout



