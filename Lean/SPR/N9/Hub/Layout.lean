import SPR.N9.Hub.Frame

/-!
# The six marks have the strict central root order
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial Bands Ratio Short

namespace Block

variable (B : Block)

abbrev a := B.low.t
abbrev b := B.high.t
abbrev u := B.mid.t
abbrev v := B.mid₂.t
abbrev x := B.late.t
abbrev y := B.last.t

abbrev r := B.D.w 1
abbrev c := B.D.w 2
abbrev s := B.D.w 3
abbrev d := B.D.w 4
abbrev h := B.D.w 5
abbrev j := B.D.w 6
abbrev l := B.D.w 7

abbrev α := B.D.z false false 0
abbrev i := B.D.z false false 1
abbrev k := B.D.z false false 2
abbrev n := B.D.z false false 3
abbrev α' := B.D.z false true 0
abbrev i' := B.D.z false true 1
abbrev k' := B.D.z false true 2
abbrev n' := B.D.z false true 3
abbrev ξ := B.D.z true true 0
abbrev β := B.D.z true true 1
abbrev N := B.D.z true true 2
abbrev o := B.D.z true true 3
abbrev ξ' := B.D.z true false 0
abbrev β' := B.D.z true false 1
abbrev N' := B.D.z true false 2
abbrev o' := B.D.z true false 3

abbrev S := B.D.Q false true
abbrev P := B.D.P false
abbrev F := B.D.A false false
abbrev H := B.D.A true true
abbrev H' := B.D.A true false
abbrev E := B.D.W false
abbrev W := B.D.W true

theorem αα' : B.α < B.α' := B.valid.order false 0
theorem α'c : B.α' < B.c := B.valid.after false true 0 2 (by decide) (by decide)
  (by decide) (by decide)
theorem aξ : B.a < B.ξ := B.low.before true true 0 (by decide) (by decide)
theorem ξi' : B.ξ < B.i' := B.valid.bands true true false true 0 1 (by decide)
theorem i'b : B.i' < B.b := B.high.after false true 1 (by decide) (by decide)
theorem i'i : B.i' < B.i := B.valid.order false 1
theorem k'j : B.k' < B.j := B.valid.after false true 2 6 (by decide) (by decide)
  (by decide) (by decide)
theorem kk' : B.k < B.k' := B.valid.order false 2
theorem n'o : B.n' < B.o := B.valid.bands false true true true 3 3 (by decide)
theorem n'n : B.n' < B.n := B.valid.order false 3
theorem no : B.n < B.o := B.valid.bands false false true true 3 3 (by decide)
theorem α'ξ' : B.α' < B.ξ' := B.valid.bands false true true false 0 0 (by decide)
theorem ξ'i : B.ξ' < B.i := B.valid.bands true false false false 0 1 (by decide)
theorem xβ' : B.x < B.β' := B.late.before true false 1 (by decide) (by decide)
theorem β'k : B.β' < B.k := B.valid.bands true false false false 1 2 (by decide)
theorem ββ' : B.β < B.β' := B.valid.order true 1
theorem hN' : B.h < B.N' := B.valid.before true false 2 5 (by decide) (by decide)
  (by decide) (by decide)
theorem N'N : B.N' < B.N := B.valid.order true 2
theorem Nn' : B.N < B.n' := B.valid.bands true true false true 2 3 (by decide)
theorem oo' : B.o < B.o' := B.valid.order true 3

def shape : SPR.N8.Central.Layout :=
  ⟨B.a,B.b,B.u,B.v,B.x,B.y,B.r,B.c,B.s,B.d,B.h,B.j,B.l,
    B.α,B.i,B.k,B.n,B.ξ,B.β,B.N,
    B.valid.wpos 1 (by decide) (by decide),B.valid.zpos false false 0,
    B.valid.mono 1 2 (by decide) (by decide) (by decide),B.αα'.trans B.α'c,
    B.low.left 2 (by decide) (by decide),B.aξ,B.ξi'.trans B.i'b,
    B.high.right 3 (by decide) (by decide),B.mid.left 3 (by decide) (by decide),
    B.mid.before false false 1 (by decide) (by decide),
    B.valid.bands false false true true 1 1 (by decide),
    B.mid₂.after true true 1 (by decide) (by decide),
    B.mid₂.right 4 (by decide) (by decide),B.late.left 4 (by decide) (by decide),
    B.xβ'.trans B.β'k,B.last.after false false 2 (by decide) (by decide),
    B.last.right 5 (by decide) (by decide),B.valid.mono 5 6 (by decide) (by decide) (by decide),
    B.valid.mono 6 7 (by decide) (by decide) (by decide),B.hN'.trans B.N'N,
    (B.valid.after true true 2 7 (by decide) (by decide) (by decide) (by decide)).le,
    B.Nn'.trans B.n'n⟩

end Block

end
end SPR.N9.Hub

