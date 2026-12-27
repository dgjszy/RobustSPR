import SPR.N9.Quartet.Frame

/-!
# The forced order, allowing all unforced coincident roots
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem τp : 0 < L.τ := L.first.pos
theorem τr : L.τ < L.r := L.first.right 1 (by decide) (by decide)
theorem rc : L.r < L.c := L.ok.mono 1 2 (by decide) (by decide) (by decide)
theorem cs : L.c < L.s := L.ok.mono 2 3 (by decide) (by decide) (by decide)
theorem su : L.s < L.u := L.a₁.left 3 (by decide) (by decide)
theorem ui : L.u < L.i := L.a₁.before false false 1 (by decide) (by decide)
theorem iA : L.i < L.A := L.ok.bands false false true true 1 1 (by decide)
theorem Av : L.A < L.v := L.a₂.after true true 1 (by decide) (by decide)
theorem vd : L.v < L.d := L.a₂.right 4 (by decide) (by decide)
theorem dx : L.d < L.x := L.b₁.left 4 (by decide) (by decide)
theorem xB : L.x < L.B := L.b₁.before true false 1 (by decide) (by decide)
theorem Bk : L.B < L.k := L.ok.bands true false false false 1 2 (by decide)
theorem ky : L.k < L.y := L.b₂.after false false 2 (by decide) (by decide)
theorem yh : L.y < L.h := L.b₂.right 5 (by decide) (by decide)
theorem hm : L.h < L.m := L.before
theorem γN : L.γ < L.N := L.ok.bands false true true false 2 2 (by decide)
theorem hj : L.h < L.j := L.ok.mono 5 6 (by decide) (by decide) (by decide)
theorem jp : L.j < L.p := L.right.left 6 (by decide) (by decide)
theorem N₁δ : L.N₁ < L.δ := L.ok.bands true true false true 2 3 (by decide)
theorem δp : L.δ < L.p := L.right.after false true 3 (by decide) (by decide)
theorem pl : L.p < L.l := L.right.right 7 (by decide) (by decide)
theorem lz : L.l < L.z := L.ok.mono 7 8 (by decide) (by decide) (by decide)
theorem zw : L.z < L.w := L.last.left 8 (by decide) (by decide)
theorem wo : L.w < L.o := L.last.before true false 3 (by decide) (by decide)
theorem rη : L.r < L.η :=
  L.ok.before true false 0 1 (by decide) (by decide) (by decide) (by decide)
theorem ηξ : L.η < L.ξ := L.ok.order true 0
theorem ξs : L.ξ < L.s := L.ok.after true true 0 3 (by decide) (by decide) (by decide) (by decide)
theorem NN₁ : L.N < L.N₁ := L.ok.order true 2
theorem lo₁ : L.l < L.o₁ :=
  L.ok.before true true 3 7 (by decide) (by decide) (by decide) (by decide)
theorem τc : L.τ < L.c := L.τr.trans L.rc
theorem τη : L.τ < L.η := L.τr.trans L.rη
theorem ηu : L.η < L.u := L.ηξ.trans (L.ξs.trans L.su)
theorem ξu : L.ξ < L.u := L.ξs.trans L.su
theorem uv : L.u < L.v := L.ui.trans (L.iA.trans L.Av)
theorem vx : L.v < L.x := L.vd.trans L.dx
theorem xy : L.x < L.y := L.xB.trans (L.Bk.trans L.ky)
theorem ux : L.u < L.x := L.uv.trans L.vx
theorem vy : L.v < L.y := L.vx.trans L.xy
theorem uy : L.u < L.y := L.uv.trans L.vy
theorem τu : L.τ < L.u := L.τη.trans L.ηu
theorem τv : L.τ < L.v := L.τu.trans L.uv
theorem τx : L.τ < L.x := L.τu.trans L.ux
theorem τy : L.τ < L.y := L.τx.trans L.xy
theorem up : 0 < L.u := L.τp.trans L.τu
theorem vpos : 0 < L.v := L.up.trans L.uv
theorem xp : 0 < L.x := L.up.trans L.ux
theorem ypos : 0 < L.y := L.xp.trans L.xy
theorem ym : L.y < L.m := L.yh.trans L.hm
theorem mp : L.m < L.p := L.limit.trans_lt (L.NN₁.trans (L.N₁δ.trans L.δp))
theorem yp : L.y < L.p := L.ym.trans L.mp
theorem vm : L.v < L.m := L.vy.trans L.ym
theorem vp : L.v < L.p := L.vm.trans L.mp
theorem pw : L.p < L.w := L.pl.trans (L.lz.trans L.zw)
theorem lw : L.l < L.w := L.lz.trans L.zw
theorem vl : L.v < L.l := L.vp.trans L.pl
theorem vj : L.v < L.j := L.vy.trans (L.yh.trans L.hj)
theorem yl : L.y < L.l := L.yp.trans L.pl
theorem yj : L.y < L.j := L.yh.trans L.hj
theorem yw : L.y < L.w := L.yl.trans L.lw
theorem mpos : 0 < L.m := L.ypos.trans L.ym
theorem pp : 0 < L.p := L.mpos.trans L.mp
theorem lp : 0 < L.l := L.pp.trans L.pl
theorem wp : 0 < L.w := L.lp.trans L.lw
theorem mN : L.m ≤ L.N := L.limit
theorem yN₁ : L.y < L.N₁ := L.ym.trans (L.mN.trans_lt L.NN₁)
theorem N₁p : L.N₁ < L.p := L.N₁δ.trans L.δp
theorem N₁l : L.N₁ < L.l := L.N₁p.trans L.pl
theorem N₁o₁ : L.N₁ < L.o₁ := L.N₁l.trans L.lo₁
theorem cu : L.c < L.u := L.cs.trans L.su
theorem cv : L.c < L.v := L.cu.trans L.uv
theorem ru : L.r < L.u := L.rc.trans L.cu
theorem rv : L.r < L.v := L.ru.trans L.uv
theorem sv : L.s < L.v := L.su.trans L.uv
theorem jl : L.j < L.l := L.jp.trans L.pl
theorem dj : L.d < L.j := L.dx.trans (L.xy.trans L.yj)
theorem By : L.B < L.y := L.Bk.trans L.ky
theorem uA : L.u < L.A := L.ui.trans L.iA
theorem Bm : L.B < L.m := L.By.trans L.ym
theorem vB : L.v < L.B := L.vx.trans L.xB
theorem mw : L.m < L.w := L.mp.trans L.pw
theorem yo : L.y < L.o := L.yw.trans L.wo
end Frame

end
end SPR.N9.Quartet
