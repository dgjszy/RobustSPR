import SPR.N9.LastSeven.CrossRatio

/-!
# Repeated comparisons along the ten rows
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

theorem rs : M.r < M.s := M.wm 1 3 (by decide) (by decide) (by decide)
theorem ab : M.a < M.b := M.strict (by decide : (0 : Fin 10) < 1)
theorem au : M.a < M.u := M.strict (by decide : (0 : Fin 10) < 2)
theorem av : M.a < M.v := M.strict (by decide : (0 : Fin 10) < 3)
theorem af : M.a < M.f := M.strict (by decide : (0 : Fin 10) < 4)
theorem ag : M.a < M.g := M.strict (by decide : (0 : Fin 10) < 5)
theorem aw : M.a < M.w := M.strict (by decide : (0 : Fin 10) < 6)
theorem ay : M.a < M.y := M.strict (by decide : (0 : Fin 10) < 7)
theorem am : M.a < M.m := M.strict (by decide : (0 : Fin 10) < 8)
theorem aq : M.a < M.q := M.strict (by decide : (0 : Fin 10) < 9)
theorem bu : M.b < M.u := M.strict (by decide : (1 : Fin 10) < 2)
theorem bv : M.b < M.v := M.strict (by decide : (1 : Fin 10) < 3)
theorem bf : M.b < M.f := M.strict (by decide : (1 : Fin 10) < 4)
theorem bg : M.b < M.g := M.strict (by decide : (1 : Fin 10) < 5)
theorem bw : M.b < M.w := M.strict (by decide : (1 : Fin 10) < 6)
theorem b_y : M.b < M.y := M.strict (by decide : (1 : Fin 10) < 7)
theorem bm : M.b < M.m := M.strict (by decide : (1 : Fin 10) < 8)
theorem bq : M.b < M.q := M.strict (by decide : (1 : Fin 10) < 9)
theorem uv : M.u < M.v := M.strict (by decide : (2 : Fin 10) < 3)
theorem uf : M.u < M.f := M.strict (by decide : (2 : Fin 10) < 4)
theorem ug : M.u < M.g := M.strict (by decide : (2 : Fin 10) < 5)
theorem uw : M.u < M.w := M.strict (by decide : (2 : Fin 10) < 6)
theorem uy : M.u < M.y := M.strict (by decide : (2 : Fin 10) < 7)
theorem um : M.u < M.m := M.strict (by decide : (2 : Fin 10) < 8)
theorem uq : M.u < M.q := M.strict (by decide : (2 : Fin 10) < 9)
theorem vf : M.v < M.f := M.strict (by decide : (3 : Fin 10) < 4)
theorem vg : M.v < M.g := M.strict (by decide : (3 : Fin 10) < 5)
theorem vw : M.v < M.w := M.strict (by decide : (3 : Fin 10) < 6)
theorem vy : M.v < M.y := M.strict (by decide : (3 : Fin 10) < 7)
theorem vm : M.v < M.m := M.strict (by decide : (3 : Fin 10) < 8)
theorem vq : M.v < M.q := M.strict (by decide : (3 : Fin 10) < 9)
theorem fg : M.f < M.g := M.strict (by decide : (4 : Fin 10) < 5)
theorem fw : M.f < M.w := M.strict (by decide : (4 : Fin 10) < 6)
theorem fy : M.f < M.y := M.strict (by decide : (4 : Fin 10) < 7)
theorem fm : M.f < M.m := M.strict (by decide : (4 : Fin 10) < 8)
theorem fq : M.f < M.q := M.strict (by decide : (4 : Fin 10) < 9)
theorem gw : M.g < M.w := M.strict (by decide : (5 : Fin 10) < 6)
theorem gy : M.g < M.y := M.strict (by decide : (5 : Fin 10) < 7)
theorem gm : M.g < M.m := M.strict (by decide : (5 : Fin 10) < 8)
theorem gq : M.g < M.q := M.strict (by decide : (5 : Fin 10) < 9)
theorem wy : M.w < M.y := M.strict (by decide : (6 : Fin 10) < 7)
theorem wq : M.w < M.q := M.strict (by decide : (6 : Fin 10) < 9)
theorem ym : M.y < M.m := M.strict (by decide : (7 : Fin 10) < 8)
theorem yq : M.y < M.q := M.strict (by decide : (7 : Fin 10) < 9)
theorem mq : M.m < M.q := M.strict (by decide : (8 : Fin 10) < 9)

end
end SPR.N9.LastSeven.Face
