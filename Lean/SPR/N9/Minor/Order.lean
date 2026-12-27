import SPR.N9.Minor.Frame

/-!
# Common partial order of the two marked orientations
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem bp : 0 < L.b := L.a₁.pos
theorem up : 0 < L.u := L.a₂.pos
theorem vp : 0 < L.v := L.b₁.pos
theorem fp : 0 < L.f := L.b₂.pos
theorem gp : 0 < L.g := L.c₁.pos
theorem wp : 0 < L.w := L.c₂.pos
theorem rp : 0 < L.r := L.ok.wpos 1 (by decide) (by decide)
theorem rc : L.r < L.c := L.ok.mono 1 2 (by decide) (by decide) (by decide)
theorem cb : L.c < L.b := L.a₁.left 2 (by decide) (by decide)
theorem bξ : L.b < L.ξ := L.a₁.before true true 0 (by decide) (by decide)
theorem ξπ : L.ξ < L.π := L.ok.bands true true false true 0 1 (by decide)
theorem πu : L.π < L.u := L.a₂.after false true 1 (by decide) (by decide)
theorem us : L.u < L.s := L.a₂.right 3 (by decide) (by decide)
theorem sv : L.s < L.v := L.b₁.left 3 (by decide) (by decide)
theorem vi : L.v < L.i := L.b₁.before false false 1 (by decide) (by decide)
theorem iA : L.i < L.A := L.ok.bands false false true true 1 1 (by decide)
theorem Af : L.A < L.f := L.b₂.after true true 1 (by decide) (by decide)
theorem fd : L.f < L.d := L.b₂.right 4 (by decide) (by decide)
theorem dg : L.d < L.g := L.c₁.left 4 (by decide) (by decide)
theorem gB : L.g < L.B := L.c₁.before true false 1 (by decide) (by decide)
theorem Bk : L.B < L.k := L.ok.bands true false false false 1 2 (by decide)
theorem kw : L.k < L.w := L.c₂.after false false 2 (by decide) (by decide)
theorem wh : L.w < L.h := L.c₂.right 5 (by decide) (by decide)
theorem hl : L.h < L.l := L.ok.mono 5 7 (by decide) (by decide) (by decide)
theorem hj : L.h < L.j := L.ok.mono 5 6 (by decide) (by decide) (by decide)
theorem jz : L.j < L.z := L.ok.mono 6 8 (by decide) (by decide) (by decide)
theorem zq : L.z < L.q := L.last.left 8 (by decide) (by decide)
theorem qo : L.q < L.o := L.last.before true false 3 (by decide) (by decide)
theorem ηξ : L.η < L.ξ := L.ok.order true 0
theorem NN₁ : L.N < L.N₁ := L.ok.order true 2
theorem No : L.N₁ < L.o₁ := L.ok.upper true true (by decide : (2 : Fin 4) < 3)

theorem ρc : L.ρ < L.c :=
  L.ok.after false true 0 2 (by decide) (by decide) (by decide) (by decide)
theorem γj : L.γ < L.j :=
  L.ok.after false true 2 6 (by decide) (by decide) (by decide) (by decide)
theorem δz : L.δ < L.z :=
  L.ok.after false true 3 8 (by decide) (by decide) (by decide) (by decide)
theorem hN : L.h < L.N :=
  L.ok.before true false 2 5 (by decide) (by decide) (by decide) (by decide)
theorem uγ : L.u < L.γ := L.a₂.before false true 2 (by decide) (by decide)
theorem γδ : L.γ < L.δ := L.ok.upper false true (by decide : (2 : Fin 4) < 3)
theorem rb : L.r < L.b := L.rc.trans L.cb
theorem ξu : L.ξ < L.u := L.ξπ.trans L.πu
theorem bu : L.b < L.u := L.bξ.trans L.ξu
theorem uv : L.u < L.v := L.us.trans L.sv
theorem bv : L.v = L.b + 1 := L.step
theorem vA : L.v < L.A := L.vi.trans L.iA
theorem vf : L.v < L.f := L.vA.trans L.Af
theorem uf : L.u < L.f := L.uv.trans L.vf
theorem ηv : L.η < L.v := L.ηξ.trans (L.ξu.trans L.uv)
theorem fg : L.f < L.g := L.fd.trans L.dg
theorem gw : L.g < L.w := L.gB.trans (L.Bk.trans L.kw)
theorem fw : L.f < L.w := L.fg.trans L.gw
theorem uw : L.u < L.w := L.uf.trans L.fw
theorem wj : L.w < L.j := L.wh.trans L.hj
theorem wz : L.w < L.z := L.wj.trans L.jz
theorem wq : L.w < L.q := L.wz.trans L.zq
theorem wN : L.w < L.N := L.wh.trans L.hN
theorem wN₁ : L.w < L.N₁ := L.wN.trans L.NN₁
theorem wo₁ : L.w < L.o₁ := L.wN₁.trans L.No
theorem fB : L.f < L.B := L.fg.trans L.gB
theorem fN : L.f < L.N := L.fw.trans L.wN
theorem fo : L.f < L.o := L.fw.trans (L.wq.trans L.qo)

end Frame

end
end SPR.N9.Minor

