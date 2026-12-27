import SPR.N9.ThirdCost.Cross

/-!
# Unrelaxed third-root estimate with the same two exterior roots
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem cap :
    M.credit < gap M.a M.i + gap M.a M.p - gap M.a M.d - gap M.a M.B +
      gap M.f M.d - gap M.f M.p + gap M.p M.N - gap M.d M.L +
      gap M.d M.q - gap M.p M.q + gap M.p M.z - gap M.a M.z +
      gap M.p M.W - gap M.a M.o + gap M.a M.n - gap M.d M.n := by
  obtain ⟨R,h⟩ := M.obtain_quad
  obtain ⟨hd,h₁⟩ := mark_d h
  obtain ⟨_,h₂⟩ := mark_p h
  have he := h₁.compare h₂ hd (M.weighted_lt h)
  have hl := cross M.gp' M.pj (M.jy.trans (M.ym.trans M.ml))
  have hh := cross M.dg M.gh M.hL
  rw [M.sixth]
  unfold mid
  linarith only [he,hl,hh,M.early_pairs,M.middle_pair,M.sorted_pair]

theorem far_saving :
    gap M.p M.N + gap M.d M.q + gap M.a M.n < gap M.a M.N + gap M.p M.q + gap M.d M.n := by
  have hn := M.yN.trans (M.Nδ.trans (M.δm.trans M.ml))
  have h₁ := cross M.dp (M.pj.trans (M.jy.trans M.yN))
    (M.Nδ.trans (M.δm.trans (M.ml.trans M.lq)))
  have h₂ := cross M.ad (M.dg.trans M.gN)
    (M.Nδ.trans (M.δm.trans (M.ml.trans (M.lq.trans M.qn))))
  linarith only [h₁,h₂]

theorem slow :
    gap M.a M.p + gap M.f M.d + gap M.i M.g < gap M.a M.g + gap M.i M.d + gap M.f M.p := by
  have h₁ := cross M.af M.fg M.gp'
  have h₂ := cross (M.iA.trans M.Af) M.fd M.dg
  linarith only [h₁,h₂]

theorem rebate :
    gap M.a M.A + gap M.a M.N + gap M.a M.W < gap M.a M.B + gap M.a M.L + gap M.a M.o := by
  have he := M.discount
  rw [M.H_low] at he
  have h₁ := (Tag.up M.aη).mul (((Tag.up M.aA).mul (Tag.up M.aN)).mul (Tag.up M.aW))
  have h₂ := (((Tag.down M.aη).mul (Tag.down (M.ag.trans M.gB))).mul
    (Tag.down (M.ag.trans M.gL))).mul (Tag.down (M.ag.trans M.go'))
  have hp := mul_pos (sub_pos.mpr M.aη) (mul_pos (mul_pos (sub_pos.mpr M.aA)
    (sub_pos.mpr M.aN)) (sub_pos.mpr M.aW))
  linarith only [h₁.compare h₂ hp he]

end
end SPR.N9.LastSeven.Face
