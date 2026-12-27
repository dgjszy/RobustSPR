import SPR.N9.Across45.Layout

/-!
# Only the strict comparisons forced by the marked directions
-/

namespace SPR.N9.Across45

noncomputable section

open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)

theorem upos : 0 < L.u := L.early.pos
theorem vpos : 0 < L.v := L.early₂.pos
theorem ppos : 0 < L.p := L.late₂.pos
theorem fpos : 0 < L.f := L.ok.zpos false false 0
theorem rη : L.r < L.η := L.ok.before true false 0 1 (by decide) (by decide)
   (by decide) (by decide)
theorem rc : L.r < L.c := L.ok.mono 1 2 (by decide) (by decide) (by decide)
theorem ca : L.c < L.a := L.low.left 2 (by decide) (by decide)
theorem aξ : L.a < L.ξ := L.low.before true true 0 (by decide) (by decide)
theorem ξπ : L.ξ < L.π := L.ok.bands true true false true 0 1 (by decide)
theorem πb : L.π < L.b := L.high.after false true 1 (by decide) (by decide)
theorem bs : L.b < L.s := L.high.right 3 (by decide) (by decide)
theorem su : L.s < L.u := L.early.left 3 (by decide) (by decide)
theorem ui : L.u < L.i := L.early.before false false 1 (by decide) (by decide)
theorem iβ : L.i < L.β := L.ok.bands false false true true 1 1 (by decide)
theorem βv : L.β < L.v := L.early₂.after true true 1 (by decide) (by decide)
theorem vd : L.v < L.d := L.early₂.right 4 (by decide) (by decide)
theorem dx : L.d < L.x := L.mid.left 4 (by decide) (by decide)
theorem xB : L.x < L.B := L.mid.before true false 1 (by decide) (by decide)
theorem Bk : L.B < L.k := L.ok.bands true false false false 1 2 (by decide)
theorem Vy : L.V < L.y := L.mid₂.after true false 2 (by decide) (by decide)
theorem hy : L.h < L.y := L.mid₂.left 5 (by decide) (by decide)
theorem yj : L.y < L.j := L.mid₂.right 6 (by decide) (by decide)
theorem xh : L.x < L.h := L.mid.right 5 (by decide) (by decide)
theorem hj : L.h < L.j := L.ok.mono 5 6 (by decide) (by decide) (by decide)
theorem jm : L.j < L.m := L.late.left 6 (by decide) (by decide)
theorem mN : L.m < L.N := L.late.before true true 2 (by decide) (by decide)
theorem Nδ : L.N < L.δ := L.ok.bands true true false true 2 3 (by decide)
theorem δp : L.δ < L.p := L.late₂.after false true 3 (by decide) (by decide)
theorem pl : L.p < L.l := L.late₂.right 7 (by decide) (by decide)
theorem lz : L.l < L.z := L.ok.mono 7 8 (by decide) (by decide) (by decide)
theorem fρ : L.f < L.ρ := L.ok.order false 0
theorem ρc : L.ρ < L.c := L.ok.after false true 0 2 (by decide) (by decide)
   (by decide) (by decide)
theorem πi : L.π < L.i := L.ok.order false 1
theorem ηξ : L.η < L.ξ := L.ok.order true 0
theorem ξs : L.ξ < L.s := L.ok.after true true 0 3 (by decide) (by decide)
   (by decide) (by decide)
theorem βB : L.β < L.B := L.ok.order true 1
theorem kγ : L.k < L.γ := L.ok.order false 2
theorem γj : L.γ < L.j := L.ok.after false true 2 6 (by decide) (by decide)
   (by decide) (by decide)
theorem γV : L.γ < L.V := L.ok.bands false true true false 2 2 (by decide)
theorem hV : L.h < L.V := L.ok.before true false 2 5 (by decide) (by decide)
   (by decide) (by decide)
theorem VN : L.V < L.N := L.ok.order true 2
theorem Nl : L.N < L.l := L.ok.after true true 2 7 (by decide) (by decide)
   (by decide) (by decide)
theorem δn : L.δ < L.n := L.ok.order false 3
theorem nO : L.n < L.O := L.ok.bands false false true true 3 3 (by decide)
theorem Oo : L.O < L.o := L.ok.order true 3
theorem nz : L.n < L.z := L.ok.after false false 3 8 (by decide) (by decide)
   (by decide) (by decide)
theorem ab : L.a < L.b := L.aξ.trans (L.ξπ.trans L.πb)
theorem bu : L.b < L.u := L.bs.trans L.su
theorem cb : L.c < L.b := L.ca.trans L.ab
theorem cu : L.c < L.u := L.cb.trans L.bu
theorem uv : L.u < L.v := L.ui.trans (L.iβ.trans L.βv)
theorem vx : L.v < L.x := L.vd.trans L.dx
theorem xy : L.x < L.y := L.xh.trans L.hy
theorem ym : L.y < L.m := L.yj.trans L.jm
theorem mp : L.m < L.p := L.mN.trans (L.Nδ.trans L.δp)
theorem pz : L.p < L.z := L.pl.trans L.lz
theorem fu : L.f < L.u := L.fρ.trans (L.ρc.trans (L.cb.trans L.bu))
theorem ρu : L.ρ < L.u := L.ρc.trans (L.cb.trans L.bu)
theorem ξu : L.ξ < L.u := L.ξπ.trans (L.πb.trans L.bu)
theorem πu : L.π < L.u := L.πb.trans L.bu
theorem ηu : L.η < L.u := L.ηξ.trans (L.ξπ.trans (L.πb.trans L.bu))
theorem au : L.a < L.u := L.aξ.trans (L.ξπ.trans (L.πb.trans L.bu))
theorem ix : L.i < L.x := L.iβ.trans (L.βv.trans L.vx)
theorem xk : L.x < L.k := L.xB.trans L.Bk
theorem kV : L.k < L.V := L.kγ.trans L.γV
theorem rpos : 0 < L.r := L.ok.wpos 1 (by decide) (by decide)
theorem cpos : 0 < L.c := L.rpos.trans L.rc
theorem vB : L.v < L.B := L.vd.trans (L.dx.trans L.xB)
theorem vh : L.v < L.h := L.vx.trans L.xh
theorem vk : L.v < L.k := L.vd.trans (L.dx.trans (L.xB.trans L.Bk))
theorem vy : L.v < L.y := L.vx.trans L.xy
theorem vm : L.v < L.m := L.vy.trans L.ym
theorem vp : L.v < L.p := L.vm.trans L.mp
theorem vγ : L.v < L.γ := L.vk.trans L.kγ
theorem vj : L.v < L.j := L.vx.trans (L.xh.trans L.hj)
theorem vN : L.v < L.N := L.vm.trans L.mN
theorem vδ : L.v < L.δ := L.vN.trans L.Nδ

theorem vl : L.v < L.l := L.vp.trans L.pl
theorem vz : L.v < L.z := L.vp.trans L.pz
theorem vO : L.v < L.O := L.vδ.trans (L.δn.trans L.nO)
theorem vn : L.v < L.n := L.vδ.trans L.δn
theorem vV : L.v < L.V := L.vx.trans (L.xh.trans L.hV)
theorem xγ : L.x < L.γ := L.xk.trans L.kγ
theorem xN : L.x < L.N := L.xy.trans (L.ym.trans L.mN)

end Layout

end
end SPR.N9.Across45
