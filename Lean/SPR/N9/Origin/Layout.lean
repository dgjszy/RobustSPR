import SPR.N9.Shift.Chords
import SPR.N9.Shift.Signs
import SPR.N8.Central.Layout

/-!
# Reverse reading before and after translation to the first true root
-/

namespace SPR.N9.Origin

noncomputable section


open Polynomial Bands Ratio Shift

structure Block where
  D : Data
  valid : D.Valid
  low : Pin D 3 false
  high : Pin D 3 true
  mid : Pin D 4 false
  mid₂ : Pin D 4 true
  late : Pin D 5 false
  last : Pin D 5 true

namespace Block

variable (B : Block)

abbrev a := B.low.t
abbrev b := B.high.t
abbrev u := B.mid.t
abbrev v := B.mid₂.t
abbrev x := B.late.t
abbrev y := B.last.t

abbrev r := B.D.w 2
abbrev c := B.D.w 3
abbrev s := B.D.w 4
abbrev d := B.D.w 5
abbrev h := B.D.w 6
abbrev j := B.D.w 7
abbrev l := B.D.w 8
abbrev α := B.D.z true false 0
abbrev i := B.D.z true false 1
abbrev k := B.D.z true false 2
abbrev n := B.D.z true false 3
abbrev α' := B.D.z true true 0
abbrev i' := B.D.z true true 1
abbrev k' := B.D.z true true 2
abbrev n' := B.D.z true true 3
abbrev ε := B.D.z false false 0
abbrev ξ := B.D.z false false 1
abbrev β := B.D.z false false 2
abbrev N := B.D.z false false 3
abbrev ε' := B.D.z false true 0
abbrev ξ' := B.D.z false true 1
abbrev β' := B.D.z false true 2
abbrev N' := B.D.z false true 3

abbrev S := B.D.Q false false
abbrev P := B.D.P true
abbrev F := B.D.A true false
abbrev H := B.D.A false false
abbrev H' := B.D.A false true
abbrev E := B.D.W true
abbrev W := B.D.W false

theorem ep : 0 < B.ε := B.valid.zpos false false 0
theorem ee' : B.ε < B.ε' := B.valid.order false 0
theorem e'r : B.ε' < B.r := B.valid.after false true 0 2 (by decide) (by decide)
  (by decide) (by decide)
theorem eα : B.ε < B.α := B.valid.bands false false true false 0 0 (by decide)
theorem αα' : B.α < B.α' := B.valid.order true 0
theorem α'c : B.α' < B.c := B.valid.after true true 0 3 (by decide) (by decide)
  (by decide) (by decide)
theorem aξ : B.a < B.ξ := B.low.before false false 1 (by decide) (by decide)
theorem ξi' : B.ξ < B.i' := B.valid.bands false false true true 1 1 (by decide)
theorem i'b : B.i' < B.b := B.high.after true true 1 (by decide) (by decide)
theorem k'j : B.k' < B.j := B.valid.after true true 2 7 (by decide) (by decide)
  (by decide) (by decide)
theorem kk' : B.k < B.k' := B.valid.order true 2
theorem n'n : B.n' < B.n := B.valid.order true 3
theorem α'ξ' : B.α' < B.ξ' := B.valid.bands true true false true 0 1 (by decide)
theorem ξ'i : B.ξ' < B.i := B.valid.bands false true true false 1 1 (by decide)
theorem xβ' : B.x < B.β' := B.late.before false true 2 (by decide) (by decide)
theorem β'k : B.β' < B.k := B.valid.bands false true true false 2 2 (by decide)
theorem hN' : B.h < B.N' := B.valid.before false true 3 6 (by decide) (by decide)
  (by decide) (by decide)
theorem N'N : B.N' < B.N := B.valid.order false 3
theorem Nn' : B.N < B.n' := B.valid.bands false false true true 3 3 (by decide)

def raw : SPR.N8.Central.Layout :=
  ⟨B.a,B.b,B.u,B.v,B.x,B.y,B.r,B.c,B.s,B.d,B.h,B.j,B.l,
    B.α,B.i,B.k,B.n,B.ξ,B.β,B.N,
    B.valid.wpos 2 (by decide) (by decide),B.valid.zpos true false 0,
    B.valid.mono 2 3 (by decide) (by decide) (by decide),B.αα'.trans B.α'c,
    B.low.left 3 (by decide) (by decide),B.aξ,B.ξi'.trans B.i'b,
    B.high.right 4 (by decide) (by decide),B.mid.left 4 (by decide) (by decide),
    B.mid.before true false 1 (by decide) (by decide),
    B.valid.bands true false false false 1 2 (by decide),
    B.mid₂.after false false 2 (by decide) (by decide),
    B.mid₂.right 5 (by decide) (by decide),B.late.left 5 (by decide) (by decide),
    B.xβ'.trans B.β'k,B.last.after true false 2 (by decide) (by decide),
    B.last.right 6 (by decide) (by decide),B.valid.mono 6 7 (by decide) (by decide) (by decide),
    B.valid.mono 7 8 (by decide) (by decide) (by decide),B.hN'.trans B.N'N,
    (B.valid.after false false 3 8 (by decide) (by decide) (by decide) (by decide)).le,
    B.Nn'.trans B.n'n⟩

def shape : SPR.N8.Central.Layout :=
  ⟨B.a-B.ε,B.b-B.ε,B.u-B.ε,B.v-B.ε,B.x-B.ε,B.y-B.ε,
    B.r-B.ε,B.c-B.ε,B.s-B.ε,B.d-B.ε,B.h-B.ε,B.j-B.ε,B.l-B.ε,
    B.α-B.ε,B.i-B.ε,B.k-B.ε,B.n-B.ε,B.ξ-B.ε,B.β-B.ε,B.N-B.ε,
    sub_pos.mpr (B.ee'.trans B.e'r),sub_pos.mpr B.eα,
    sub_lt_sub_right B.raw.rc _,sub_lt_sub_right B.raw.αc _,sub_lt_sub_right B.raw.ca _,
    sub_lt_sub_right B.raw.aξ _,sub_lt_sub_right B.raw.ξb _,sub_lt_sub_right B.raw.bs _,
    sub_lt_sub_right B.raw.su _,sub_lt_sub_right B.raw.ui _,sub_lt_sub_right B.raw.iβ _,
    sub_lt_sub_right B.raw.βv _,sub_lt_sub_right B.raw.vd _,sub_lt_sub_right B.raw.dx _,
    sub_lt_sub_right B.raw.xk _,sub_lt_sub_right B.raw.ky _,sub_lt_sub_right B.raw.yh _,
    sub_lt_sub_right B.raw.hj _,sub_lt_sub_right B.raw.jl _,sub_lt_sub_right B.raw.hN _,
    sub_le_sub_right B.raw.Nl _,sub_lt_sub_right B.raw.Nn _⟩

end Block

end
end SPR.N9.Origin

