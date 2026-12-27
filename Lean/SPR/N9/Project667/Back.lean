import SPR.N9.Project667.Logs

/-!
# Transport of all four far differences and the physical prefactor
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def tailPrice (t v o : ℝ) := gap 1 t + gap v t + gap t (M.pr M.z) + gap t o -
    gap (M.pr M.h) t - gap (M.pr M.γ) t - gap t (M.pr M.l) - gap (M.pr M.δ) t -
    gap t M.horizon

def common := gap M.a M.j + gap M.a M.z - gap M.a M.h - gap M.a M.γ -
    gap M.a M.l - gap M.a M.δ + Real.log M.beam

theorem aL : M.a < M.L := M.ag.trans M.gL
theorem ao : M.a < M.o := M.ag.trans M.go'
theorem az : M.a < M.z := M.ag.trans M.gz
theorem an : M.a < M.n := M.ag.trans M.gn
theorem al : M.a < M.l := M.ag.trans M.gl
theorem ah : M.a < M.h := M.ag.trans M.gh
theorem aγ : M.a < M.γ := M.ag.trans M.gγ
theorem aδ : M.a < M.δ := M.ag.trans M.gδ
theorem γw : M.γ < M.w := M.γL.trans M.Lw
theorem hw : M.h < M.w := M.hL.trans M.Lw

theorem transport {t v o : ℝ} (ht : M.w ≤ t) (hl : t < M.l) (hv : M.a < v)
    (hj : M.j ≠ t) (he : v ≠ t) (ho : t < o) (hd : M.δ ≠ t) :
    M.rear t v o + gap M.a t =
      M.tailPrice (M.pr t) (M.pr v) (M.pr o) + gap M.a v + gap M.a o + M.common := by
  have ha := M.aw.trans_le ht
  unfold rear tailPrice common
  rw [M.log_gap M.aj ha hj,M.log_gap hv ha he,
    M.log_gap ha M.az (hl.trans (M.lq.trans M.qz)).ne,M.log_gap ha (ha.trans ho) ho.ne,
    M.log_gap M.ah ha (M.hw.trans_le ht).ne,M.log_gap M.aγ ha (M.γw.trans_le ht).ne,
    M.log_gap ha M.al hl.ne,M.log_gap M.aδ ha hd,M.pr_j]
  linarith only [M.log_top ha]

theorem middle_transport :
    M.rear M.m M.N M.W + gap M.a M.m =
      M.tailPrice (M.pr M.m) (M.pr M.N) (M.pr M.W) + gap M.a M.N + gap M.a M.W + M.common :=
  M.transport M.wm.le M.ml M.aN M.jm.ne (M.Nδ.trans M.δm).ne (M.mq.trans (M.qn.trans M.nW))
    M.δm.ne

end
end SPR.N9.LastSeven.Face
