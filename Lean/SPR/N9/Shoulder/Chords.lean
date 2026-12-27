import SPR.N9.Shoulder.Actual
import SPR.N9.Origin.Actual
import SPR.N8.Stack.Tail

/-!
# The contact ratios survive the full nonic translation
-/

namespace SPR.N9.Shoulder

noncomputable section


open Polynomial Shift Origin Ratio SPR.N8 Short.Layout

variable (B : Block)

theorem main_steps :
    step B.x B.y B.ε + step B.x B.y B.d + step B.x B.y B.j + step B.x B.y B.N' ≤
      step B.x B.y B.u + step B.x B.y B.i + step B.x B.y B.h +
      step B.x B.y B.l + step B.x B.y B.n := by
  have he := B.late.balance B.last B.valid true false (by decide) (by decide)
  rw [B.late.edge_growth B.last B.valid false true (by decide),
    B.late.edge_growth B.last B.valid true false (by decide),
    B.late.odd_growth B.last B.valid,B.late.even_growth B.last B.valid] at he
  have h₁ := step_left B.raw.xy (B.αα'.trans B.α'ξ')
    (B.ξ'i.trans (B.raw.iv.trans B.raw.vx))
  have h₂ := step_middle B.xβ' B.β'k B.raw.ky
  have h₃ := step_left B.raw.xy B.raw.rc (B.raw.ca.trans (B.raw.ab.trans B.raw.bx))
  have h₄ := step_left B.raw.xy B.ee' (B.e'r.trans (B.raw.rs.trans B.raw.sx))
  have h₅ := step_left B.raw.xy B.raw.su (B.raw.uv.trans B.raw.vx)
  linarith! only [he,h₁,h₂,h₃,h₄,h₅]

theorem sharp_steps :
    growth B.x B.y B.S < step B.x B.y B.ε + step B.x B.y B.c + step B.x B.y B.d +
      step B.x B.y B.j + step B.x B.y B.u + step B.x B.y B.v + step B.x B.y B.N := by
  have hg : growth B.x B.y B.H = step B.x B.y B.ε + step B.x B.y B.ξ +
      step B.x B.y B.β + step B.x B.y B.N :=
    four_growth (B.valid.upper false false (by decide : (0 : Fin 4) < 1))
      (B.valid.upper false false (by decide : (1 : Fin 4) < 2))
      (B.valid.upper false false (by decide : (2 : Fin 4) < 3))
      (B.valid.deg false false) (B.valid.root _ _ _) (B.valid.root _ _ _)
      (B.valid.root _ _ _) (B.valid.root _ _ _) B.hx.ne B.hy.ne
  have h₁ := step_left B.raw.xy (B.raw.ξb.trans B.raw.bu) (B.raw.uv.trans B.raw.vx)
  have h₂ := step_left B.raw.xy B.raw.βv B.raw.vx
  have hh := B.gap
  rw [B.late.even_growth B.last B.valid,hg] at hh
  linarith! only [hh,h₁,h₂]

theorem main : Stack.chord B.shape (B.N' - B.ε) := by
  let L := B.shape
  have hj := L.yh.trans L.hj
  have hg : L.y < B.N' - B.ε := L.yh.trans (sub_lt_sub_right B.hN' _)
  have hu := L.uv.trans L.vx
  have hi := L.iv.trans L.vx
  have hl := L.yh.trans L.hl
  unfold Stack.chord
  dsimp only
  rw [chord_exp L.xp.ne' (L.xp.trans L.xy).ne',
    chord_exp L.dx.ne' (L.dx.trans L.xy).ne',chord_exp (L.xy.trans hj).ne hj.ne,
    chord_exp (L.xy.trans hg).ne hg.ne,chord_exp hu.ne' (hu.trans L.xy).ne',
    chord_exp hi.ne' (hi.trans L.xy).ne',chord_exp (L.xy.trans L.yh).ne L.yh.ne,
    chord_exp (L.xy.trans hl).ne hl.ne,chord_exp (L.xy.trans L.yn).ne L.yn.ne]
  simp only [← Real.exp_add,Real.exp_le_exp,L,Block.shape,moved_zero,moved_step]
  exact main_steps B

theorem sharp : Stack.sharp B.shape (taylor B.ε B.S) := by
  let L := B.shape
  have hj := L.yh.trans L.hj
  have hc := L.ca.trans (L.ab.trans L.bx)
  have hu := L.uv.trans L.vx
  have hx : 0 < (taylor B.ε B.S).eval L.x := (moved _ _ _).trans_gt (B.late_pos B.late)
  have hy : 0 < (taylor B.ε B.S).eval L.y := (moved _ _ _).trans_gt (B.late_pos B.last)
  unfold Stack.sharp
  dsimp only
  rw [ratio_exp hx hy,chord_exp L.xp.ne' (L.xp.trans L.xy).ne',
    chord_exp hc.ne' (hc.trans L.xy).ne',chord_exp L.dx.ne' (L.dx.trans L.xy).ne',
    chord_exp (L.xy.trans hj).ne hj.ne,chord_exp hu.ne' (hu.trans L.xy).ne',
    chord_exp L.vx.ne' (L.vx.trans L.xy).ne',chord_exp (L.xy.trans L.yN).ne L.yN.ne]
  simp only [← Real.exp_add,Real.exp_lt_exp,L,Block.shape,moved_growth,moved_zero,moved_step]
  exact sharp_steps B
end
end SPR.N9.Shoulder

