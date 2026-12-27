import SPR.N9.SplitGain.Frame

/-!
# Root order used by both low-gain arguments
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

theorem rp : 0 < L.r := L.ok.wpos 1 (by decide) (by decide)
theorem αp : 0 < L.α := L.ok.zpos false false 0
theorem ap : 0 < L.a := L.first.pos
theorem fp : 0 < L.f := L.left.pos
theorem gp : 0 < L.g := L.right.pos
theorem ra : L.r < L.a := L.first.left 1 (by decide) (by decide)
theorem aρ : L.a < L.ρ := L.first.before false true 0 (by decide) (by decide)
theorem ρc : L.ρ < L.c :=
  L.ok.after false true 0 2 (by decide) (by decide) (by decide) (by decide)
theorem ρπ : L.ρ < L.π := L.ok.upper false true (by decide : (0 : Fin 4) < 1)
theorem cπ : L.c < L.π :=
  L.ok.before false true 1 2 (by decide) (by decide) (by decide) (by decide)
theorem cs : L.c < L.s := L.ok.mono 2 3 (by decide) (by decide) (by decide)
theorem ξs : L.ξ < L.s :=
  L.ok.after true true 0 3 (by decide) (by decide) (by decide) (by decide)
theorem su : L.s < L.u := L.low.left 3 (by decide) (by decide)
theorem ui : L.u < L.i := L.low.before false false 1 (by decide) (by decide)
theorem iA : L.i < L.A := L.ok.bands false false true true 1 1 (by decide)
theorem Av : L.A < L.v := L.high.after true true 1 (by decide) (by decide)
theorem vd : L.v < L.d := L.high.right 4 (by decide) (by decide)
theorem df : L.d < L.f := L.left.left 4 (by decide) (by decide)
theorem fB : L.f < L.B := L.left.before true false 1 (by decide) (by decide)
theorem Bk : L.B < L.k := L.ok.bands true false false false 1 2 (by decide)
theorem kg : L.k < L.g := L.right.after false false 2 (by decide) (by decide)
theorem gh : L.g < L.h := L.right.right 5 (by decide) (by decide)
theorem hj : L.h < L.j := L.ok.mono 5 6 (by decide) (by decide) (by decide)
theorem jl : L.j < L.l := L.ok.mono 6 7 (by decide) (by decide) (by decide)
theorem lz : L.l < L.z := L.ok.mono 7 8 (by decide) (by decide) (by decide)
theorem αρ : L.α < L.ρ := L.ok.order false 0
theorem ρη : L.ρ < L.η := L.ok.bands false true true false 0 0 (by decide)
theorem ηξ : L.η < L.ξ := L.ok.order true 0
theorem ξπ : L.ξ < L.π := L.ok.bands true true false true 0 1 (by decide)
theorem πi : L.π < L.i := L.ok.order false 1
theorem kγ : L.k < L.γ := L.ok.order false 2
theorem γj : L.γ < L.j :=
  L.ok.after false true 2 6 (by decide) (by decide) (by decide) (by decide)
theorem δn : L.δ < L.n := L.ok.order false 3
theorem γL₃ : L.γ < L.L₃ := L.ok.bands false true true false 2 2 (by decide)
theorem hN : L.h < L.N :=
  L.ok.before true true 2 5 (by decide) (by decide) (by decide) (by decide)
theorem Nδ : L.N < L.δ := L.ok.bands true true false true 2 3 (by decide)
theorem nW₄ : L.n < L.W₄ := L.ok.bands false false true true 3 3 (by decide)
theorem up : 0 < L.u := L.low.pos
theorem vp : 0 < L.v := L.high.pos
theorem κp : 0 < L.κ := L.ok.top false false
theorem μp : 0 < L.μ := L.ok.top false true
theorem θp : 0 < L.θ := L.ok.top true true
theorem Nl : L.N < L.l :=
  L.ok.after true true 2 7 (by decide) (by decide) (by decide) (by decide)
theorem lW₄ : L.l < L.W₄ :=
  L.ok.before true true 3 7 (by decide) (by decide) (by decide) (by decide)
theorem rc : L.r < L.c := L.ra.trans (L.aρ.trans L.ρc)
theorem ac : L.a < L.c := L.aρ.trans L.ρc
theorem as : L.a < L.s := L.ac.trans L.cs
theorem rs : L.r < L.s := L.ra.trans L.as
theorem cu : L.c < L.u := L.cs.trans L.su
theorem au : L.a < L.u := L.as.trans L.su
theorem ru : L.r < L.u := L.ra.trans L.au
theorem ξu : L.ξ < L.u := L.ξs.trans L.su
theorem αu : L.α < L.u := L.αρ.trans (L.ρc.trans L.cu)
theorem aη : L.a < L.η := L.aρ.trans L.ρη
theorem aξ : L.a < L.ξ := L.aη.trans L.ηξ
theorem rξ : L.r < L.ξ := L.ra.trans L.aξ
theorem αξ : L.α < L.ξ := L.αρ.trans (L.ρη.trans L.ηξ)
theorem ρu : L.ρ < L.u := L.ρc.trans L.cu
theorem uv : L.u < L.v := L.ui.trans (L.iA.trans L.Av)
theorem iv : L.i < L.v := L.iA.trans L.Av
theorem vf : L.v < L.f := L.vd.trans L.df
theorem fg : L.f < L.g := L.fB.trans (L.Bk.trans L.kg)
theorem fk : L.f < L.k := L.fB.trans L.Bk
theorem kh : L.k < L.h := L.kg.trans L.gh
theorem dk : L.d < L.k := L.df.trans L.fk
theorem vh : L.v < L.h := L.vf.trans (L.fg.trans L.gh)
theorem vk : L.v < L.k := L.vf.trans L.fk
theorem dh : L.d < L.h := L.dk.trans L.kh
theorem sv : L.s < L.v := L.su.trans L.uv
theorem sf : L.s < L.f := L.sv.trans L.vf
theorem af : L.a < L.f := L.au.trans (L.uv.trans L.vf)
theorem rv : L.r < L.v := L.ru.trans L.uv
theorem cv : L.c < L.v := L.cu.trans L.uv
theorem ξv : L.ξ < L.v := L.ξu.trans L.uv
theorem αv : L.α < L.v := L.αu.trans L.uv
theorem Af : L.A < L.f := L.Av.trans L.vf
theorem aπ : L.a < L.π := L.aρ.trans L.ρπ
theorem πv : L.π < L.v := L.πi.trans L.iv
theorem ηv : L.η < L.v := L.ηξ.trans L.ξv
theorem αη : L.α < L.η := L.αρ.trans L.ρη
theorem αi : L.α < L.i := L.αρ.trans (L.ρπ.trans L.πi)
theorem δW₄ : L.δ < L.W₄ := L.δn.trans L.nW₄
theorem jz : L.j < L.z := L.jl.trans L.lz
theorem Nn : L.N < L.n := L.Nδ.trans L.δn
end Frame

end
end SPR.N9.SplitGain

