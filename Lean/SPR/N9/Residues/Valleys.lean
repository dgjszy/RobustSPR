import SPR.N9.Residues.TrueSigns

/-!
# The other four contact readings are strictly negative
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem at_u : L.compare.eval L.u < 0 := by
  have hF := L.ok.second false false (by linarith only [L.αρ,L.ρη,L.ηb,L.bc,L.cu])
      (L.uξ.trans (L.ξπ.trans (L.πi)))
  have hG := L.ok.second false true (by linarith only [L.ρη,L.ηb,L.bc,L.cu])
      (L.uξ.trans (L.ξπ))
  have hH := L.ok.second true false (L.ηb.trans (L.bc.trans L.cu))
      (by linarith only [L.uξ,L.ξs,L.sA,L.Av,L.vd,L.df,L.fB])
  have hI := L.ok.first true true (L.uξ)
  rw [L.reading]
  exact Corner.from_left (L.u₀.sign false) hG
    (mul_neg_of_neg_of_pos hF hI)
    (mul_pos_of_neg_of_neg hG hH)
    (L.zero L.u₀ (by decide) (by decide))

theorem at_f : L.compare.eval L.f < 0 := by
  have hF := L.ok.third false false (by linarith only [L.iA,L.Av,L.vd,L.df])
      (L.fB.trans L.Bk)
  have hG := L.ok.third false true (x := L.f) (by linarith only [L.πi,L.iA,L.Av,L.vd,L.df])
      (by linarith only [L.fB,L.Bk,L.kg,L.gh,L.hw,L.wγ])
  have hH := L.ok.second true false
      (by linarith only [L.ηb,L.bc,L.cu,L.uξ,L.ξs,L.sA,L.Av,L.vd,L.df])
      (L.fB)
  have hI := L.ok.third true true (L.Av.trans (L.vd.trans L.df))
      (by linarith only [L.fB,L.Bk,L.kg,L.gh,L.hw,L.wγ,L.γL₃,L.L₃N])
  rw [L.reading]
  exact Corner.inside_left (L.f₀.sign false) hF
    (mul_pos hF hI)
    (mul_neg_of_pos_of_neg hG hH)
    (L.zero L.f₀ (by decide) (by decide))

theorem at_g : L.compare.eval L.g < 0 := by
  have hF := L.fourth false false (L.kg)
      (by linarith only [L.gh,L.hw,L.wγ,L.γj,L.jδ,L.δy,L.yl,L.lm,L.mn])
  have hG := L.ok.third false true (by linarith only [L.πi,L.iA,L.Av,L.vd,L.df,L.fB,L.Bk,L.kg])
      (L.gh.trans (L.hw.trans (L.wγ)))
  have hH := L.ok.third true false (L.Bk.trans L.kg)
      (by linarith only [L.gh,L.hw,L.wγ,L.γL₃])
  have hI := L.ok.third true true (x := L.g) (by linarith only [L.Av,L.vd,L.df,L.fB,L.Bk,L.kg])
      (by linarith only [L.gh,L.hw,L.wγ,L.γL₃,L.L₃N])
  rw [L.reading]
  exact Corner.inside_right (L.g₀.sign false) hF
    (mul_neg_of_neg_of_pos hF hI)
    (mul_pos hG hH)
    (L.zero L.g₀ (by decide) (by decide))

theorem at_y : L.compare.eval L.y < 0 := by
  have hF := L.fourth false false (by linarith only [L.kg,L.gh,L.hw,L.wγ,L.γj,L.jδ,L.δy])
      (L.yl.trans (L.lm.trans L.mn))
  have hG := L.last false true (L.δy)
  have hH := L.fourth true false (L.L₃N.trans (L.Nδ.trans (L.δy)))
      (by linarith only [L.yl,L.lm,L.mn,L.nW₄,L.W₄o])
  have hI := L.fourth true true (L.Nδ.trans (L.δy))
      (by linarith only [L.yl,L.lm,L.mn,L.nW₄])
  rw [L.reading]
  exact Corner.from_right (L.y₀.sign false) hG
    (mul_pos_of_neg_of_neg hF hI)
    (mul_neg_of_pos_of_neg hG hH)
    (L.zero L.y₀ (by decide) (by decide))
end Row
end
end SPR.N9.Residues
