import SPR.N9.NearChord.Odd

/-!
# Using g directly and avoiding a divided difference at h = k
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Bow

theorem gh_weight {R : ℝ[X]} (h : M.Residual R) :
    weighted R M.q M.l M.g < weighted R M.q M.l M.h := by
  have h₁ := initial_rate h
  have ht := h.top.symm ▸ M.sp
  have hl := h.bound.nonneg M.l (M.gp.le.trans M.gl.le)
  have h₂ := chord_lt (R := R) ht hl M.lq M.lowg.le M.alow M.gl
  have h₃ := chord_lt (R := R) ht hl M.lq M.gh.le M.lowg M.hl
  rw [← sub_pos,chord h.bound.degree M.gl M.hl]
  exact mul_pos (sub_pos.mpr M.gh) (h₁.trans (h₂.trans h₃))

theorem near_log :
    gap M.g M.l + gap M.d M.h + gap M.f M.g + gap M.h M.j >
    gap M.h M.l + gap M.d M.g + gap M.f M.h + gap M.g M.j := by
  obtain ⟨R,h⟩ := M.obtain_quad
  have hp : 0 < (M.reduced true).eval M.g := by
    rw [reduced,eval_add,eval_mul,eval_mul]
    exact add_pos (mul_pos M.Xg M.Gg) (M.odd_term le_rfl M.gh.le).1
  obtain ⟨hg,h₁⟩ := divided_tag h M.fg M.gq M.ag M.gl (Tag.same hp)
  obtain ⟨_,h₂⟩ := divided_tag h M.fh (M.hj.trans M.jq) (M.ag.trans M.gh) M.hl M.at_h
  have he := h₁.compare h₂ hg (M.gh_weight h)
  have h₃ := M.above_g
  unfold oddPrice at he h₃
  have hc := cross (M.cs.trans M.sv) M.vg M.gh
  have hx := cross (M.ξs.trans M.sv) M.vg M.gh
  have ha := cross M.Af M.fg M.gh
  have hn := cross M.gh (M.hL.trans M.LN) (M.Nδ.trans (M.δm.trans M.mq))
  have hz := shorter M.gh (M.hj.trans (M.jq.trans M.qz))
  have hw := shorter M.gh (M.hL.trans (M.LN.trans M.NW))
  linarith only [he,h₃,hc,hx,ha,hn,hz,hw]

end
end SPR.N9.LastSeven.Face
