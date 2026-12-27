import SPR.N9.Residues.TrueSigns

/-!
# The six positive contact readings
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem at_a : 0 < L.compare.eval L.a := by
  rw [L.reading]
  refine Corner.atP (L.a₀.sign false)
    (mul_pos L.ap (L.a₀.sign true)) (L.spread false L.ap)
    (L.spread true L.ap) (L.zero L.a₀ (by decide) (by decide)) ?_
  exact mul_pos
    (L.ok.first false true (L.aρ))
    (L.ok.first true false (L.aρ.trans (L.ρη)))

theorem at_b : 0 < L.compare.eval L.b := by
  rw [L.reading]
  refine Corner.atP (L.b₀.sign false)
    (mul_pos L.bp (L.b₀.sign true)) (L.spread false L.bp)
    (L.spread true L.bp) (L.zero L.b₀ (by decide) (by decide)) ?_
  exact mul_pos_of_neg_of_neg
    (L.ok.second false true (L.ρη.trans (L.ηb))
      (by linarith only [L.bc,L.cu,L.uξ,L.ξπ]))
    (L.ok.second true false (L.ηb)
      (by linarith only [L.bc,L.cu,L.uξ,L.ξs,L.sA,L.Av,L.vd,L.df,L.fB]))

theorem at_v : 0 < L.compare.eval L.v := by
  rw [L.reading]
  refine Corner.atQ (L.v₀.sign false)
    (mul_neg_of_pos_of_neg L.vp (L.v₀.sign true)) (L.spread false L.vp)
    (L.spread true L.vp) (L.zero L.v₀ (by decide) (by decide)) ?_
  exact mul_pos
    (L.ok.third false false (L.iA.trans L.Av)
      (by linarith only [L.vd,L.df,L.fB,L.Bk]))
    (L.ok.third true true (L.Av)
      (by linarith only [L.vd,L.df,L.fB,L.Bk,L.kg,L.gh,L.hw,L.wγ,L.γL₃,L.L₃N]))

theorem at_w : 0 < L.compare.eval L.w := by
  rw [L.reading]
  refine Corner.atP (L.w₀.sign false)
    (mul_pos L.wp (L.w₀.sign true)) (L.spread false L.wp)
    (L.spread true L.wp) (L.zero L.w₀ (by decide) (by decide)) ?_
  exact mul_pos
    (L.ok.third false true (by linarith only [L.πi,L.iA,L.Av,L.vd,L.df,L.fB,L.Bk,L.kg,L.gh,L.hw])
      (L.wγ))
    (L.ok.third true false (by linarith only [L.Bk,L.kg,L.gh,L.hw])
      (L.wγ.trans (L.γL₃)))

theorem at_m : 0 < L.compare.eval L.m := by
  rw [L.reading]
  refine Corner.atQ (L.m₀.sign false)
    (mul_neg_of_pos_of_neg L.mp (L.m₀.sign true)) (L.spread false L.mp)
    (L.spread true L.mp) (L.zero L.m₀ (by decide) (by decide)) ?_
  exact mul_pos_of_neg_of_neg
    (L.fourth false false (by linarith only [L.kg,L.gh,L.hw,L.wγ,L.γj,L.jδ,L.δy,L.yl,L.lm])
      (L.mn))
    (L.fourth true true (by linarith only [L.Nδ,L.δy,L.yl,L.lm])
      (L.mn.trans (L.nW₄)))

theorem at_q : 0 < L.compare.eval L.q := by
  rw [L.reading]
  refine Corner.atQ (L.q₀.sign false)
    (mul_neg_of_pos_of_neg L.qp (L.q₀.sign true)) (L.spread false L.qp)
    (L.spread true L.qp) (L.zero L.q₀ (by decide) (by decide)) ?_
  exact mul_pos
    (L.last false false (L.nW₄.trans (L.W₄q)))
    (L.last true true (L.W₄q))
end Row
end
end SPR.N9.Residues
