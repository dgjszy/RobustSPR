import SPR.N9.Bend.Fan

/-!
# Order for the seven contacts read in the positive direction
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


abbrev a := L.left.t
abbrev b := L.right.t
abbrev u := L.early.t
abbrev v := L.late.t
abbrev f := L.low.t
abbrev g := L.high.t
abbrev w := L.fifth.t
abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7
abbrev z := L.D.w 8
abbrev α := L.D.z false false 0
abbrev i := L.D.z false false 1
abbrev k := L.D.z false false 2
abbrev n := L.D.z false false 3
abbrev ρ := L.D.z false true 0
abbrev π := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev δ := L.D.z false true 3
abbrev η := L.D.z true false 0
abbrev B := L.D.z true false 1
abbrev L₃ := L.D.z true false 2
abbrev o := L.D.z true false 3

abbrev ξ := L.D.z true true 0
abbrev A := L.D.z true true 1
abbrev N := L.D.z true true 2
abbrev W₄ := L.D.z true true 3

abbrev S := L.D.Q false false
abbrev Q := L.D.Q false true
abbrev H := L.D.A true false
abbrev H₁ := L.D.A true true
abbrev E := L.D.W false
abbrev W := L.D.W true

abbrev K := L.D.Q true true

abbrev P := L.D.Q true false
abbrev X := L.D.P false
abbrev C := L.D.P true
abbrev F := L.D.A false false
abbrev F₁ := L.D.A false true
abbrev κ := L.F.coeff 4
abbrev μ := L.F₁.coeff 4
abbrev θ := L.H₁.coeff 4

abbrev Z := max L.z L.o

theorem fp : 0 < L.f := L.low.pos
theorem gp : 0 < L.g := L.high.pos
theorem ap : 0 < L.a := L.left.pos
theorem aρ : L.a < L.ρ := L.left.before false true 0 (by decide) (by decide)
theorem αρ : L.α < L.ρ := L.ok.order false 0
theorem ρη : L.ρ < L.η := L.ok.bands false true true false 0 0 (by decide)
theorem ηb : L.η < L.b := L.right.after true false 0 (by decide) (by decide)
theorem ab : L.a < L.b := L.aρ.trans (L.ρη.trans L.ηb)
theorem bc : L.b < L.c := L.right.right 2 (by decide) (by decide)
theorem cu : L.c < L.u := L.early.left 2 (by decide) (by decide)
theorem uξ : L.u < L.ξ := L.early.before true true 0 (by decide) (by decide)
theorem ξπ : L.ξ < L.π := L.ok.bands true true false true 0 1 (by decide)
theorem πi : L.π < L.i := L.ok.order false 1
theorem iA : L.i < L.A := L.ok.bands false false true true 1 1 (by decide)
theorem Av : L.A < L.v := L.late.after true true 1 (by decide) (by decide)
theorem vd : L.v < L.d := L.late.right 4 (by decide) (by decide)
theorem df : L.d < L.f := L.low.left 4 (by decide) (by decide)
theorem fB : L.f < L.B := L.low.before true false 1 (by decide) (by decide)
theorem Bk : L.B < L.k := L.ok.bands true false false false 1 2 (by decide)
theorem kg : L.k < L.g := L.high.after false false 2 (by decide) (by decide)
theorem gh : L.g < L.h := L.high.right 5 (by decide) (by decide)
theorem hw : L.h < L.w := L.fifth.left 5 (by decide) (by decide)
theorem wγ : L.w < L.γ := L.fifth.before false true 2 (by decide) (by decide)
theorem γL₃ : L.γ < L.L₃ := L.ok.bands false true true false 2 2 (by decide)
theorem jδ : L.j < L.δ :=
  L.ok.before false true 3 6 (by decide) (by decide) (by decide) (by decide)
theorem δn : L.δ < L.n := L.ok.order false 3
theorem nW : L.n < L.W₄ := L.ok.bands false false true true 3 3 (by decide)
theorem Wo : L.W₄ < L.o := L.ok.order true 3
theorem nz : L.n < L.z :=
  L.ok.after false false 3 8 (by decide) (by decide) (by decide) (by decide)
theorem hj : L.h < L.j := L.ok.mono 5 6 (by decide) (by decide) (by decide)
theorem jl : L.j < L.l := L.ok.mono 6 7 (by decide) (by decide) (by decide)
theorem lz : L.l < L.z := L.ok.mono 7 8 (by decide) (by decide) (by decide)
theorem αη : L.α < L.η := L.αρ.trans L.ρη
theorem ηf : L.η < L.f := L.ηb.trans ((L.right.right 4 (by decide) (by decide)).trans L.df)
theorem ρf : L.ρ < L.f := L.ρη.trans L.ηf
theorem πf : L.π < L.f := L.πi.trans (L.iA.trans (L.Av.trans (L.vd.trans L.df)))
theorem bf : L.b < L.f := (L.right.right 4 (by decide) (by decide)).trans L.df
theorem fg : L.f < L.g := L.fB.trans (L.Bk.trans L.kg)
theorem gw : L.g < L.w := L.gh.trans L.hw
theorem gj : L.g < L.j := L.gh.trans L.hj
theorem gδ : L.g < L.δ := L.gj.trans L.jδ
theorem gn : L.g < L.n := L.gδ.trans L.δn
theorem bW : L.b < L.w := L.bf.trans (L.fg.trans L.gw)

end Fan

end
end SPR.N9.Bend

