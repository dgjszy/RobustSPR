import SPR.N9.Fall.First
import SPR.N9.Fall.Pair

/-!
# All four pairs with the same lower-lower middle pair
-/

namespace SPR.N9.Relay

noncomputable section


open Normal Fall Polynomial

/-- The additional rows, in either physical direction. -/
structure Rows where
  F : Frame
  last1 : Pin F.D 1 true
  first3 : Pin F.D 3 false
  last5 : Pin F.D 5 true
  first7 : Pin F.D 7 false

namespace Rows

variable (T : Rows)

abbrev D := T.F.D
theorem ok : T.D.Valid := T.F.valid

abbrev b := T.last1.t
abbrev u := T.first3.t
abbrev y := T.last5.t
abbrev p := T.first7.t
abbrev a := T.F.a
abbrev r := T.F.r
abbrev c := T.F.c
abbrev s := T.F.s
abbrev d := T.F.d
abbrev h := T.F.h
abbrev j := T.F.j
abbrev l := T.F.l
abbrev z := T.F.z
abbrev v := T.F.v
abbrev f := T.F.f
abbrev w := T.F.w
abbrev q := T.F.q
abbrev g := T.F.g
abbrev α := T.F.α
abbrev i := T.F.i
abbrev k := T.F.k
abbrev n := T.F.n
abbrev ρ := T.F.ρ
abbrev π := T.F.π
abbrev γ := T.F.γ
abbrev δ := T.F.δ
abbrev η := T.F.η
abbrev B := T.F.B
abbrev L := T.F.L
abbrev o := T.F.o
abbrev ξ := T.F.ξ
abbrev A := T.F.A
abbrev N := T.F.N
abbrev W := T.F.W

def rev : Rows where
  F := T.F.rev
  last1 := Pin.reverse T.ok (by decide) (by decide) T.first7
  first3 := Pin.reverse T.ok (by decide) (by decide) T.last5
  last5 := Pin.reverse T.ok (by decide) (by decide) T.first3
  first7 := Pin.reverse T.ok (by decide) (by decide) T.last1

theorem ηb : T.η < T.b := T.last1.after true false 0 (by decide) (by decide)
theorem bc : T.b < T.c := T.last1.right 2 (by decide) (by decide)
theorem su : T.s < T.u := T.first3.left 3 (by decide) (by decide)
theorem ui : T.u < T.i := T.first3.before false false 1 (by decide) (by decide)
theorem Ly : T.L < T.y := T.last5.after true false 2 (by decide) (by decide)
theorem yj : T.y < T.j := T.last5.right 6 (by decide) (by decide)
theorem lp : T.l < T.p := T.first7.left 7 (by decide) (by decide)
theorem pn : T.p < T.n := T.first7.before false false 3 (by decide) (by decide)
theorem Wq : T.W < T.q := T.F.far.after true true 3 (by decide) (by decide)
theorem qz : T.q < T.z := T.F.far.right 8 (by decide) (by decide)

theorem ab : T.a < T.b := T.F.aη.trans T.ηb
theorem cu : T.c < T.u := T.F.cs.trans T.su
theorem bu : T.b < T.u := T.bc.trans T.cu
theorem uv : T.u < T.v := T.ui.trans T.F.iv
theorem vw : T.v < T.w := T.F.vh.trans T.F.hw
theorem wy : T.w < T.y := T.F.wγ.trans (T.F.γL.trans T.Ly)
theorem jp : T.j < T.p := T.F.jl.trans T.lp
theorem yp : T.y < T.p := T.yj.trans T.jp
theorem pq : T.p < T.q := T.pn.trans (T.F.nW.trans T.Wq)
theorem ap : 0 < T.a := T.F.ear.pos
theorem bp : 0 < T.b := T.last1.pos
theorem up : 0 < T.u := T.first3.pos
theorem vp : 0 < T.v := T.F.end3.pos
theorem wp : 0 < T.w := T.F.start5.pos
theorem yp' : 0 < T.y := T.last5.pos
theorem pp : 0 < T.p := T.first7.pos
theorem qp : 0 < T.q := T.F.far.pos

end Rows

end
end SPR.N9.Relay

