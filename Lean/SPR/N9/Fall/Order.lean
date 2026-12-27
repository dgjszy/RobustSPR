import SPR.N9.Fall.Frame

/-!
# All comparisons are strict paths in the physical root bands
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)

theorem rp : 0 < F.r := F.valid.wpos 1 (by decide) (by decide)
theorem αp : 0 < F.α := F.valid.zpos _ _ _
theorem ra : F.r < F.a := F.ear.left 1 (by decide) (by decide)
theorem aρ : F.a < F.ρ := F.ear.before false true 0 (by decide) (by decide)
theorem ρc : F.ρ < F.c := F.valid.after false true 0 2 (by decide) (by decide)
  (by decide) (by decide)
theorem αρ : F.α < F.ρ := F.valid.order false 0
theorem ρη : F.ρ < F.η := F.valid.bands false true true false 0 0 (by decide)
theorem ηξ : F.η < F.ξ := F.valid.order true 0
theorem ξπ : F.ξ < F.π := F.valid.bands true true false true 0 1 (by decide)
theorem ξs : F.ξ < F.s := F.valid.after true true 0 3 (by decide) (by decide)
  (by decide) (by decide)
theorem cs : F.c < F.s := F.valid.mono 2 3 (by decide) (by decide) (by decide)
theorem sv : F.s < F.v := F.end3.left 3 (by decide) (by decide)
theorem cπ : F.c < F.π := F.valid.before false true 1 2 (by decide) (by decide)
  (by decide) (by decide)
theorem πi : F.π < F.i := F.valid.order false 1
theorem iA : F.i < F.A := F.valid.bands false false true true 1 1 (by decide)
theorem Av : F.A < F.v := F.end3.after true true 1 (by decide) (by decide)
theorem vd : F.v < F.d := F.end3.right 4 (by decide) (by decide)
theorem df : F.d < F.f := F.lo.left 4 (by decide) (by decide)
theorem fB : F.f < F.B := F.lo.before true false 1 (by decide) (by decide)
theorem Bk : F.B < F.k := F.valid.bands true false false false 1 2 (by decide)
theorem kg : F.k < F.g := F.hi.after false false 2 (by decide) (by decide)
theorem gh : F.g < F.h := F.hi.right 5 (by decide) (by decide)
theorem hw : F.h < F.w := F.start5.left 5 (by decide) (by decide)
theorem wγ : F.w < F.γ := F.start5.before false true 2 (by decide) (by decide)
theorem γj : F.γ < F.j := F.valid.after false true 2 6 (by decide) (by decide)
  (by decide) (by decide)
theorem γL : F.γ < F.L := F.valid.bands false true true false 2 2 (by decide)
theorem LN : F.L < F.N := F.valid.order true 2
theorem Nδ : F.N < F.δ := F.valid.bands true true false true 2 3 (by decide)
theorem jδ : F.j < F.δ := F.valid.before false true 3 6 (by decide) (by decide)
  (by decide) (by decide)
theorem δn : F.δ < F.n := F.valid.order false 3
theorem nW : F.n < F.W := F.valid.bands false false true true 3 3 (by decide)
theorem Wo : F.W < F.o := F.valid.order true 3
theorem jl : F.j < F.l := F.valid.mono 6 7 (by decide) (by decide) (by decide)
theorem lz : F.l < F.z := F.valid.mono 7 8 (by decide) (by decide) (by decide)
theorem Nl : F.N < F.l := F.valid.after true true 2 7 (by decide) (by decide)
  (by decide) (by decide)
theorem nz : F.n < F.z := F.valid.after false false 3 8 (by decide) (by decide)
  (by decide) (by decide)
theorem lW : F.l < F.W := F.valid.before true true 3 7 (by decide) (by decide)
  (by decide) (by decide)
theorem rρ : F.r < F.ρ := F.ra.trans F.aρ
theorem ρs : F.ρ < F.s := F.ρc.trans F.cs
theorem αη : F.α < F.η := F.αρ.trans F.ρη
theorem rc : F.r < F.c := F.rρ.trans F.ρc
theorem ac : F.a < F.c := F.aρ.trans F.ρc
theorem aη : F.a < F.η := F.aρ.trans F.ρη
theorem ηs : F.η < F.s := F.ηξ.trans F.ξs
theorem αξ : F.α < F.ξ := F.αη.trans F.ηξ
theorem rs : F.r < F.s := F.rc.trans F.cs
theorem cv : F.c < F.v := F.cs.trans F.sv
theorem ξv : F.ξ < F.v := F.ξs.trans F.sv
theorem iv : F.i < F.v := F.iA.trans F.Av
theorem vf : F.v < F.f := F.vd.trans F.df
theorem αs : F.α < F.s := F.αη.trans F.ηs
theorem rv : F.r < F.v := F.rs.trans F.sv
theorem as : F.a < F.s := F.aη.trans F.ηs
theorem av : F.a < F.v := F.as.trans F.sv
theorem sf : F.s < F.f := F.sv.trans F.vf
theorem af : F.a < F.f := F.av.trans F.vf
theorem αf : F.α < F.f := F.αs.trans F.sf
theorem cf : F.c < F.f := F.cv.trans F.vf
theorem ηf : F.η < F.f := F.ηs.trans F.sf
theorem ξf : F.ξ < F.f := F.ξs.trans F.sf
theorem rf : F.r < F.f := F.rv.trans F.vf
theorem if₀ : F.i < F.f := F.iv.trans F.vf
theorem fk : F.f < F.k := F.fB.trans F.Bk
theorem Bg : F.B < F.g := F.Bk.trans F.kg
theorem fg : F.f < F.g := F.fk.trans F.kg
theorem kh : F.k < F.h := F.kg.trans F.gh
theorem hγ : F.h < F.γ := F.hw.trans F.wγ
theorem hL : F.h < F.L := F.hγ.trans F.γL
theorem hj : F.h < F.j := F.hγ.trans F.γj
theorem hN : F.h < F.N := F.hL.trans F.LN
theorem hδ : F.h < F.δ := F.hN.trans F.Nδ
theorem jn : F.j < F.n := F.jδ.trans F.δn
theorem Nn : F.N < F.n := F.Nδ.trans F.δn
theorem hn : F.h < F.n := F.hj.trans F.jn

end Frame

end
end SPR.N9.Fall

