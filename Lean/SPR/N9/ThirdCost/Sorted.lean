import SPR.N9.LastGrowth.Reserve

/-!
# Sorting the two central zeros, allowing a tie
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

open Bow
abbrev p := min M.h M.k
abbrev T := max M.h M.k

theorem Bp : M.B < M.p := lt_min M.Bh M.Bk
theorem gp' : M.g < M.p := M.gB.trans M.Bp
theorem pL : M.p < M.L := (min_le_left _ _).trans_lt M.hL
theorem pj : M.p < M.j := M.pL.trans (M.Lw.trans M.wj)
theorem pl : M.p < M.l := M.pj.trans (M.jy.trans (M.ym.trans M.ml))
theorem dp : M.d < M.p := M.dg.trans M.gp'
theorem pT : M.p ≤ M.T := min_le_max
theorem vd : M.v < M.d := M.vf.trans M.fd
theorem pd : 0 < M.d := M.init.trans_lt M.ad
theorem pq : M.p < M.q := M.pl.trans M.lq

theorem weighted_lt {R : ℝ[X]} (h : M.Residual R) :
    weighted R M.q M.l M.d < weighted R M.q M.l M.p := by
  have hd := M.dp.trans M.pl
  have h₁ := initial_rate h
  have ht := h.top.symm ▸ M.sp
  have hl := h.bound.nonneg M.l (M.pd.le.trans hd.le)
  have h₂ := chord_lt (R := R) ht hl M.lq (M.lowv.trans M.vd).le M.alow hd
  have h₃ := chord_lt (R := R) ht hl M.lq M.dp.le (M.lowv.trans M.vd) M.pl
  rw [← sub_pos,chord h.bound.degree hd M.pl]
  exact mul_pos (sub_pos.mpr M.dp) (h₁.trans (h₂.trans h₃))

theorem vanishes : (M.p-M.h)*(M.p-M.k) = 0 := by
  rcases le_total M.h M.k with h|h
  · simp [p,min_eq_left h]
  simp [p,min_eq_right h]

end
end SPR.N9.LastSeven.Face
