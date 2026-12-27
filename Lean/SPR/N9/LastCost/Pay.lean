import SPR.N9.LastCost.Spend

/-!
# Pay for the three contacts, charging the same cubic width
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

variable {M} {J : ℝ[X]} (h : Peel M.upper J M.b M.u M.w)
include h

theorem short : growth M.y M.m J < M.priceOf M.s := by
  have by' := M.bu.trans M.uy
  have he := h.rate M.yP M.mP
  have h₁ := step_left M.ym M.rb by'
  have h₂ := step_left M.ym (M.ρη.trans M.ηu) M.uy
  have h₃ := step_left M.ym (M.πi.trans M.iA) M.Ay
  have h₄ := step_left M.ym (M.hL.trans M.Lw) M.wy
  have h₅ := step_left M.ym (M.γL.trans M.Lw) M.wy
  have h₆ := step_right M.ym M.ml (M.lq.trans (M.qn.trans M.nW))
  have h₇ := step_middle M.yN M.Nδ M.δm
  have h₈ := step_left M.ym (M.pos 1 (by decide)) by'
  have h₉ := step_left M.ym (M.pos 2 (by decide)) M.uy
  have hx := step_left M.ym (M.init.trans_lt M.aξ)
    (M.ξπ.trans (M.πi.trans (M.iA.trans M.Ay)))
  have hc := M.cost
  have hs := M.spent
  unfold priceOf at *
  change step M.y M.m 0 < step M.y M.m M.b at h₈
  change step M.y M.m 0 < step M.y M.m M.u at h₉
  linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hx,hc,hs]

theorem weight : J.eval M.m*(M.y-M.s) < J.eval M.y*(M.m-M.s) := by
  have hy := h.pos M.yP
  have hm := h.pos M.mP
  have hs := sub_pos.mpr (M.sv.trans M.vy)
  have ht := sub_pos.mpr (M.sv.trans M.vm)
  apply (Real.log_lt_log_iff (mul_pos hm hs) (mul_pos hy ht)).mp
  rw [Real.log_mul hm.ne' hs.ne',Real.log_mul hy.ne' ht.ne']
  have hh := short h
  unfold growth priceOf step changeLog at hh
  linarith only [hh]

end
end SPR.N9.LastSeven.Face
