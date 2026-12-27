import SPR.N9.LastSeven.Layout

/-!
# Physical order in the face
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

theorem pos (i : Fin 10) (h : 0 < i) : 0 < M.t i := M.init.trans_lt (M.strict h)

theorem ar : M.a < M.r := M.right 0 1 (by decide) (by decide)
theorem rb : M.r < M.b := M.left 1 1 (by decide) (by decide)
theorem bρ : M.b < M.ρ := M.before 1 (M.pos 1 (by decide)) false 0 (by decide)
theorem ρη : M.ρ < M.η := M.bands false true true false 0 0 (by decide)
theorem ηu : M.η < M.u := M.after 2 (M.pos 2 (by decide)) true 0 (by decide)
theorem uc : M.u < M.c := M.right 2 2 (by decide) (by decide)
theorem cs : M.c < M.s := M.wm 2 3 (by decide) (by decide) (by decide)
theorem sv : M.s < M.v := M.left 3 3 (by decide) (by decide)
theorem vi : M.v < M.i := M.before 3 (M.pos 3 (by decide)) false 1 (by decide)
theorem iA : M.i < M.A := M.bands false false true true 1 1 (by decide)
theorem Af : M.A < M.f := M.after 4 (M.pos 4 (by decide)) true 1 (by decide)
theorem fd : M.f < M.d := M.right 4 4 (by decide) (by decide)
theorem dg : M.d < M.g := M.left 5 4 (by decide) (by decide)
theorem gB : M.g < M.B := M.before 5 (M.pos 5 (by decide)) true 1 (by decide)
theorem Bk : M.B < M.k := M.bands true false false false 1 2 (by decide)
theorem kγ : M.k < M.γ := M.order false 2
theorem γL : M.γ < M.L := M.bands false true true false 2 2 (by decide)
theorem Lw : M.L < M.w := M.after 6 (M.pos 6 (by decide)) true 2 (by decide)
theorem wj : M.w < M.j := M.right 6 6 (by decide) (by decide)
theorem jy : M.j < M.y := M.left 7 6 (by decide) (by decide)
theorem yN : M.y < M.N := M.before 7 (M.pos 7 (by decide)) true 2 (by decide)
theorem Nδ : M.N < M.δ := M.bands true true false true 2 3 (by decide)
theorem δm : M.δ < M.m := M.after 8 (M.pos 8 (by decide)) false 3 (by decide)
theorem ml : M.m < M.l := M.right 8 7 (by decide) (by decide)
theorem lq : M.l < M.q := M.left 9 7 (by decide) (by decide)
theorem qn : M.q < M.n := M.before 9 (M.pos 9 (by decide)) false 3 (by decide)
theorem nW : M.n < M.W := M.bands false false true true 3 3 (by decide)
theorem ηξ : M.η < M.ξ := M.order true 0
theorem ξs : M.ξ < M.s := (M.xBetween true 1).2 0 (by decide)
theorem cπ : M.c < M.π := (M.cBetween true 0).2 1 (by decide)
theorem ξπ : M.ξ < M.π := M.bands true true false true 0 1 (by decide)
theorem πi : M.π < M.i := M.order false 1
theorem Bh : M.B < M.h := (M.xBetween false 2).2 1 (by decide)
theorem hL : M.h < M.L := (M.xBetween false 2).1
theorem nz : M.n < M.z := (M.cBetween false 3).1
theorem Wo : M.W < M.o := M.order true 3

end
end SPR.N9.LastSeven.Face
