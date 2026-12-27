import SPR.N9.Normal.Chords

/-!
# Two opposite spectra with four double contacts apiece
-/

namespace SPR.N9.Diagonal

noncomputable section

open Polynomial Bands Ratio Normal

structure Layout where
  D : Data
  valid : D.Valid
  flat : (D.A true true).coeff 4 = (D.A true false).coeff 4
  low : Pin D 1 false
  high : Pin D 1 true
  m₁ : Pin D 3 false
  m₂ : Pin D 3 true
  late : Pin D 5 false
  last : Pin D 5 true
  pen : Pin D 7 false
  final : Pin D 7 true

namespace Layout

variable (L : Layout)

abbrev a := L.low.t
abbrev b := L.high.t
abbrev u := L.m₁.t
abbrev v := L.m₂.t
abbrev w := L.late.t
abbrev p := L.pen.t
abbrev q := L.final.t
abbrev y := L.last.t

abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7
abbrev z := L.D.w 8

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

abbrev F := L.D.A false true
abbrev F₀ := L.D.A false false
abbrev H := L.D.A true true
abbrev H₀ := L.D.A true false
abbrev E := L.D.W false
abbrev W := L.D.W true
abbrev B := (L.D.P true).coeff 4 * L.H.coeff 4
def K (u : Bool) := (L.D.P false).coeff 4 * (L.D.A false u).coeff 4 / L.B
def S := L.α + L.β + L.γ + L.ζ
def S₀ := L.α₀ + L.β₀ + L.γ₀ + L.ζ₀
def δ := L.c+L.d+L.j+L.z+L.i₀+L.k₀+L.n₀+L.o₀-2*(L.a+L.b+L.w+L.y)
def ε := L.c+L.d+L.j+L.z+L.i+L.k+L.n+L.o-2*(L.u+L.v+L.p+L.q)
def g := L.K true - L.δ
def m := L.K false - L.ε

theorem Bp : 0 < L.B := mul_pos (L.valid.lead _) (L.valid.top _ _)

theorem Kp (u : Bool) : 0 < L.K u :=
  div_pos (mul_pos (L.valid.lead _) (L.valid.top _ _)) L.Bp

theorem K_mul (u : Bool) :
    L.B * L.K u = (L.D.P false).coeff 4 * (L.D.A false u).coeff 4 := by
  rw [K,mul_div_cancel₀ _ L.Bp.ne']

theorem rp : 0 < L.r := L.valid.wpos 1 (by decide) (by decide)
theorem ra : L.r < L.a := L.low.left 1 (by decide) (by decide)
theorem aα : L.a < L.α := L.low.before false true 0 (by decide) (by decide)
theorem αi₀ : L.α < L.i₀ := L.valid.bands false true true false 0 0 (by decide)
theorem i₀b : L.i₀ < L.b := L.high.after true false 0 (by decide) (by decide)
theorem bc : L.b < L.c := L.high.right 2 (by decide) (by decide)
theorem cs : L.c < L.s := L.valid.mono 2 3 (by decide) (by decide) (by decide)
theorem su : L.s < L.u := L.m₁.left 3 (by decide) (by decide)
theorem uβ₀ : L.u < L.β₀ := L.m₁.before false false 1 (by decide) (by decide)
theorem kv : L.k < L.v := L.m₂.after true true 1 (by decide) (by decide)
theorem vd : L.v < L.d := L.m₂.right 4 (by decide) (by decide)
theorem dh : L.d < L.h := L.valid.mono 4 5 (by decide) (by decide) (by decide)
theorem hw : L.h < L.w := L.late.left 5 (by decide) (by decide)
theorem wγ : L.w < L.γ := L.late.before false true 2 (by decide) (by decide)
theorem n₀y : L.n₀ < L.y := L.last.after true false 2 (by decide) (by decide)
theorem yj : L.y < L.j := L.last.right 6 (by decide) (by decide)
theorem lp : L.l < L.p := L.pen.left 7 (by decide) (by decide)
theorem pζ₀ : L.p < L.ζ₀ := L.pen.before false false 3 (by decide) (by decide)
theorem oq : L.o < L.q := L.final.after true true 3 (by decide) (by decide)
theorem qz : L.q < L.z := L.final.right 8 (by decide) (by decide)
theorem cβ : L.c < L.β := L.valid.before false true 1 2 (by decide) (by decide)
  (by decide) (by decide)
theorem ββ₀ : L.β < L.β₀ := L.valid.order false 1
theorem iβ : L.i < L.β := L.valid.bands true true false true 0 1 (by decide)
theorem β₀k : L.β₀ < L.k := L.valid.bands false false true true 1 1 (by decide)
theorem dγ₀ : L.d < L.γ₀ := L.valid.before false false 2 4 (by decide) (by decide)
  (by decide) (by decide)
theorem γ₀γ : L.γ₀ < L.γ := L.valid.order false 2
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
theorem cu : L.c < L.u := L.cs.trans L.su
theorem bu : L.b < L.u := L.bc.trans L.cu
theorem β₀v : L.β₀ < L.v := L.β₀k.trans L.kv
theorem uv : L.u < L.v := L.uβ₀.trans L.β₀v
theorem vw : L.v < L.w := (L.vd.trans L.dh).trans L.hw
theorem γy : L.γ < L.y := L.γn₀.trans L.n₀y
theorem wy : L.w < L.y := L.wγ.trans L.γy
theorem yl : L.y < L.l := L.yj.trans L.jl
theorem yp : L.y < L.p := L.yl.trans L.lp
theorem ζ₀q : L.ζ₀ < L.q := L.ζ₀o.trans L.oq
theorem pq : L.p < L.q := L.pζ₀.trans L.ζ₀q

end Layout

end
end SPR.N9.Diagonal

