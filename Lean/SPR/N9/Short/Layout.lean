import SPR.N9.Short.Chords

/-!
# A single-end packet with two initial pairs and one later pair
-/

namespace SPR.N9.Short

open Polynomial Bands Ratio

structure Layout (m : ℕ) where
  D : Data
  valid : D.Valid
  low : Pin D 1 false
  high : Pin D 1 true
  m₁ : Pin D 2 false
  m₂ : Pin D 2 true
  late : Pin D m false
  last : Pin D m true

namespace Layout

noncomputable section

variable {m : ℕ} (L : Layout m)

abbrev a := L.low.t
abbrev b := L.high.t
abbrev u := L.m₁.t
abbrev v := L.m₂.t
abbrev x := L.late.t
abbrev y := L.last.t

abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7

abbrev α := L.D.z false true 0
abbrev β := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev ζ := L.D.z false true 3
abbrev α₀ := L.D.z false false 0
abbrev β₀ := L.D.z false false 1
abbrev γ₀ := L.D.z false false 2
abbrev ζ₀ := L.D.z false false 3

abbrev i := L.D.z true true 0
abbrev k := L.D.z true true 1
abbrev n := L.D.z true true 2
abbrev o := L.D.z true true 3
abbrev i₀ := L.D.z true false 0
abbrev k₀ := L.D.z true false 1
abbrev n₀ := L.D.z true false 2
abbrev o₀ := L.D.z true false 3

abbrev Q := L.D.Q true true
abbrev F := L.D.A false true
abbrev F₀ := L.D.A false false
abbrev H := L.D.A true true
abbrev H₀ := L.D.A true false
abbrev E := L.D.W false
abbrev W := L.D.W true
abbrev A := (L.D.P false).coeff 4 * L.F.coeff 4

theorem A_pos : 0 < L.A := mul_pos (L.valid.lead) (L.valid.top _ _)
theorem rp : 0 < L.r := L.valid.wpos 1 (by decide) (by decide)
theorem ra : L.r < L.a := L.low.left 1 (by decide) (by decide)
theorem aα : L.a < L.α := L.low.before false true 0 (by decide) (by decide)
theorem αi₀ : L.α < L.i₀ := L.valid.bands false true true false 0 0 (by decide)
theorem i₀b : L.i₀ < L.b := L.high.after true false 0 (by decide) (by decide)
theorem bc : L.b < L.c := L.high.right 2 (by decide) (by decide)
theorem cu : L.c < L.u := L.m₁.left 2 (by decide) (by decide)
theorem ui : L.u < L.i := L.m₁.before true true 0 (by decide) (by decide)
theorem iβ : L.i < L.β := L.valid.bands true true false true 0 1 (by decide)
theorem βv : L.β < L.v := L.m₂.after false true 1 (by decide) (by decide)
theorem vs : L.v < L.s := L.m₂.right 3 (by decide) (by decide)
theorem β₀k : L.β₀ < L.k := L.valid.bands false false true true 1 1 (by decide)
theorem dγ₀ : L.d < L.γ₀ := L.valid.before false false 2 4 (by decide) (by decide)
  (by decide) (by decide)
theorem γ₀γ : L.γ₀ < L.γ := L.valid.order false 2
theorem γj : L.γ < L.j := L.valid.after false true 2 6 (by decide) (by decide)
  (by decide) (by decide)
theorem jζ : L.j < L.ζ := L.valid.before false true 3 6 (by decide) (by decide)
  (by decide) (by decide)
theorem ζζ₀ : L.ζ < L.ζ₀ := L.valid.order false 3
theorem ζ₀o : L.ζ₀ < L.o := L.valid.bands false false true true 3 3 (by decide)
theorem oo₀ : L.o < L.o₀ := L.valid.order true 3
theorem kk₀ : L.k < L.k₀ := L.valid.order true 1
theorem k₀h : L.k₀ < L.h := L.valid.after true false 1 5 (by decide) (by decide)
  (by decide) (by decide)
theorem hn₀ : L.h < L.n₀ := L.valid.before true false 2 5 (by decide) (by decide)
  (by decide) (by decide)
theorem n₀n : L.n₀ < L.n := L.valid.order true 2
theorem nl : L.n < L.l := L.valid.after true true 2 7 (by decide) (by decide)
  (by decide) (by decide)
theorem k₀γ : L.k₀ < L.γ := L.valid.bands true false false true 1 2 (by decide)
theorem γn₀ : L.γ < L.n₀ := L.valid.bands false true true false 2 2 (by decide)
theorem nζ : L.n < L.ζ := L.valid.bands true true false true 2 3 (by decide)
theorem jl : L.j < L.l := L.valid.mono 6 7 (by decide) (by decide) (by decide)
theorem α₀α : L.α₀ < L.α := L.valid.order false 0
theorem αb : L.α < L.b := L.αi₀.trans L.i₀b
theorem ab : L.a < L.b := L.aα.trans L.αb
theorem ac : L.a < L.c := L.ab.trans L.bc
theorem rc : L.r < L.c := L.ra.trans L.ac
theorem bu : L.b < L.u := L.bc.trans L.cu
theorem iv : L.i < L.v := L.iβ.trans L.βv
theorem uv : L.u < L.v := L.ui.trans L.iv
theorem dγ : L.d < L.γ := L.dγ₀.trans L.γ₀γ
theorem γn : L.γ < L.n := L.γn₀.trans L.n₀n
theorem vk : L.v < L.k := L.m₂.before true true 1 (by decide) (by decide)
theorem ck : L.c < L.k := L.cu.trans (L.uv.trans L.vk)
theorem vd : L.v < L.d := L.m₂.right 4 (by decide) (by decide)
theorem vγ : L.v < L.γ := L.vd.trans L.dγ
theorem cγ : L.c < L.γ := L.cu.trans (L.uv.trans L.vγ)
theorem cj : L.c < L.j := L.cγ.trans L.γj
theorem ζo : L.ζ < L.o := L.ζζ₀.trans L.ζ₀o
theorem co : L.c < L.o := L.cj.trans (L.jζ.trans L.ζo)
theorem αc : L.α < L.c := L.αb.trans L.bc
theorem bv : L.b < L.v := L.bu.trans L.uv

theorem sd : L.s < L.d := L.valid.mono 3 4 (by decide) (by decide) (by decide)
theorem dh : L.d < L.h := L.valid.mono 4 5 (by decide) (by decide) (by decide)
theorem cd : L.c < L.d := L.cu.trans (L.uv.trans L.vd)
theorem dζ : L.d < L.ζ := L.dγ.trans (L.γj.trans L.jζ)
theorem dl : L.d < L.l := L.dγ.trans (L.γj.trans L.jl)
theorem cl : L.c < L.l := L.cj.trans L.jl
theorem cζ : L.c < L.ζ := L.cj.trans L.jζ
theorem kh : L.k < L.h := L.kk₀.trans L.k₀h
theorem cv : L.c < L.v := L.cu.trans L.uv
theorem cβ : L.c < L.β := L.cu.trans (L.ui.trans L.iβ)
theorem cn : L.c < L.n := L.cγ.trans L.γn
theorem kc : L.k < L.γ := L.kk₀.trans L.k₀γ

variable (T : Layout 3)

theorem sx : T.s < T.x := T.late.left 3 (by decide) (by decide)
theorem xβ₀ : T.x < T.β₀ := T.late.before false false 1 (by decide) (by decide)
theorem ky : T.k < T.y := T.last.after true true 1 (by decide) (by decide)
theorem yd : T.y < T.d := T.last.right 4 (by decide) (by decide)
theorem vx : T.v < T.x := T.vs.trans T.sx
theorem cx : T.c < T.x := T.cu.trans (T.uv.trans T.vx)
theorem xk : T.x < T.k := T.xβ₀.trans T.β₀k
theorem xy : T.x < T.y := T.xk.trans T.ky
theorem yγ : T.y < T.γ := T.yd.trans T.dγ

variable (V : Layout 5)

theorem hx : V.h < V.x := V.late.left 5 (by decide) (by decide)
theorem xγ : V.x < V.γ := V.late.before false true 2 (by decide) (by decide)
theorem n₀y : V.n₀ < V.y := V.last.after true false 2 (by decide) (by decide)
theorem γy : V.γ < V.y := V.γn₀.trans V.n₀y
theorem yj : V.y < V.j := V.last.right 6 (by decide) (by decide)

end
end Layout
end SPR.N9.Short



