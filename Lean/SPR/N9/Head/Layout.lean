import SPR.N9.Shift.Chords

/-!
# Seven actual contacts for the shifted head

The letters a,b and x,y denote the two reading pairs. The intermediate
pair u,v belongs to the nonnegative spectrum to be divided.
-/

namespace SPR.N9.Head

open Polynomial Bands Ratio Shift

structure Layout where
  D : Data
  valid : D.Valid
  first : Pin D 1 true
  low : Pin D 2 false
  high : Pin D 2 true
  m₁ : Pin D 3 false
  m₂ : Pin D 3 true
  late : Pin D 4 false
  last : Pin D 4 true

namespace Layout

noncomputable section

variable (L : Layout)

abbrev τ := L.first.t
abbrev a := L.low.t
abbrev b := L.high.t
abbrev u := L.m₁.t
abbrev v := L.m₂.t
abbrev x := L.late.t
abbrev y := L.last.t

abbrev r := L.D.w 2
abbrev c := L.D.w 3
abbrev s := L.D.w 4
abbrev d := L.D.w 5
abbrev h := L.D.w 6
abbrev j := L.D.w 7
abbrev l := L.D.w 8

abbrev α := L.D.z true true 0
abbrev β := L.D.z true true 1
abbrev γ := L.D.z true true 2
abbrev ζ := L.D.z true true 3
abbrev α₀ := L.D.z true false 0
abbrev β₀ := L.D.z true false 1
abbrev γ₀ := L.D.z true false 2
abbrev ζ₀ := L.D.z true false 3

abbrev ε := L.D.z false false 0
abbrev i := L.D.z false false 1
abbrev k := L.D.z false false 2
abbrev n := L.D.z false false 3
abbrev ε₀ := L.D.z false true 0
abbrev i₀ := L.D.z false true 1
abbrev k₀ := L.D.z false true 2
abbrev n₀ := L.D.z false true 3

abbrev Q := L.D.Q false true
abbrev F := L.D.A true true
abbrev F₀ := L.D.A true false
abbrev J := L.D.A false false
abbrev J₀ := L.D.A false true
abbrev E := L.D.W true
abbrev W := L.D.W false

theorem τr : L.τ < L.r := L.first.right 2 (by decide) (by decide)
theorem ra : L.r < L.a := L.low.left 2 (by decide) (by decide)
theorem aα : L.a < L.α := L.low.before true true 0 (by decide) (by decide)
theorem αi₀ : L.α < L.i₀ := L.valid.bands true true false true 0 1 (by decide)
theorem i₀b : L.i₀ < L.b := L.high.after false true 1 (by decide) (by decide)
theorem bc : L.b < L.c := L.high.right 3 (by decide) (by decide)
theorem cu : L.c < L.u := L.m₁.left 3 (by decide) (by decide)
theorem ui : L.u < L.i := L.m₁.before false false 1 (by decide) (by decide)
theorem iβ : L.i < L.β := L.valid.bands false false true true 1 1 (by decide)
theorem βv : L.β < L.v := L.m₂.after true true 1 (by decide) (by decide)
theorem vs : L.v < L.s := L.m₂.right 4 (by decide) (by decide)
theorem sx : L.s < L.x := L.late.left 4 (by decide) (by decide)
theorem xβ₀ : L.x < L.β₀ := L.late.before true false 1 (by decide) (by decide)
theorem β₀k : L.β₀ < L.k := L.valid.bands true false false false 1 2 (by decide)
theorem ky : L.k < L.y := L.last.after false false 2 (by decide) (by decide)
theorem yd : L.y < L.d := L.last.right 5 (by decide) (by decide)
theorem dγ₀ : L.d < L.γ₀ := L.valid.before true false 2 5 (by decide) (by decide)
  (by decide) (by decide)
theorem γ₀γ : L.γ₀ < L.γ := L.valid.order true 2
theorem γj : L.γ < L.j := L.valid.after true true 2 7 (by decide) (by decide)
  (by decide) (by decide)
theorem jζ : L.j < L.ζ := L.valid.before true true 3 7 (by decide) (by decide)
  (by decide) (by decide)
theorem ζζ₀ : L.ζ < L.ζ₀ := L.valid.order true 3

theorem εε₀ : L.ε < L.ε₀ := L.valid.order false 0
theorem ε₀τ : L.ε₀ < L.τ := L.first.after false true 0 (by decide) (by decide)
theorem kk₀ : L.k < L.k₀ := L.valid.order false 2
theorem k₀h : L.k₀ < L.h := L.valid.after false true 2 6 (by decide) (by decide)
  (by decide) (by decide)
theorem hn₀ : L.h < L.n₀ := L.valid.before false true 3 6 (by decide) (by decide)
  (by decide) (by decide)
theorem n₀n : L.n₀ < L.n := L.valid.order false 3
theorem nl : L.n < L.l := L.valid.after false false 3 8 (by decide) (by decide)
  (by decide) (by decide)
theorem k₀γ : L.k₀ < L.γ := L.valid.bands false true true true 2 2 (by decide)
theorem γn₀ : L.γ < L.n₀ := L.valid.bands true true false true 2 3 (by decide)
theorem α₀τ : L.α₀ < L.τ := L.first.after true false 0 (by decide) (by decide)
theorem εα₀ : L.ε < L.α₀ := L.valid.bands false false true false 0 0 (by decide)

theorem τa : L.τ < L.a := L.τr.trans L.ra
theorem αb : L.α < L.b := L.αi₀.trans L.i₀b
theorem ab : L.a < L.b := L.aα.trans L.αb
theorem ac : L.a < L.c := L.ab.trans L.bc
theorem bu : L.b < L.u := L.bc.trans L.cu
theorem iv : L.i < L.v := L.iβ.trans L.βv
theorem uv : L.u < L.v := L.ui.trans L.iv
theorem vx : L.v < L.x := L.vs.trans L.sx
theorem cx : L.c < L.x := L.cu.trans (L.uv.trans L.vx)
theorem xk : L.x < L.k := L.xβ₀.trans L.β₀k
theorem xy : L.x < L.y := L.xk.trans L.ky
theorem dγ : L.d < L.γ := L.dγ₀.trans L.γ₀γ
theorem yγ : L.y < L.γ := L.yd.trans L.dγ
theorem k₀n : L.k₀ < L.n := L.k₀h.trans (L.hn₀.trans L.n₀n)
theorem vk : L.v < L.k := L.vx.trans L.xk
theorem ck : L.c < L.k := L.cx.trans L.xk

end
end Layout
end SPR.N9.Head

