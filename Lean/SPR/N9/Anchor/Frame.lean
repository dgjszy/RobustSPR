import SPR.N9.Normal.Reverse
import SPR.N9.Normal.Chords

/-!
# The opposite four-cut corner and the first three inverse rows
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

/-- Only seven finite readings are needed. -/
structure Frame where
  D : Data
  valid : D.Valid
  flat : (D.W false).coeff 0 = 0
  first : Pin D 0 true
  low : Pin D 1 false
  mid : Pin D 2 true
  low₃ : Pin D 3 false
  high₃ : Pin D 3 true
  low₇ : Pin D 7 false
  high₇ : Pin D 7 true

namespace Frame

variable (L : Frame)

abbrev τ := L.first.t
abbrev a := L.low.t
abbrev b := L.mid.t
abbrev u := L.low₃.t
abbrev v := L.high₃.t
abbrev p := L.low₇.t
abbrev q := L.high₇.t

abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7
abbrev z := L.D.w 8
abbrev ρ := L.D.z false true 0
abbrev π := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev δ := L.D.z false true 3
abbrev η := L.D.z true false 0
abbrev B := L.D.z true false 1
abbrev L₀ := L.D.z true false 2
abbrev o := L.D.z true false 3
abbrev ξ := L.D.z true true 0
abbrev A := L.D.z true true 1
abbrev N := L.D.z true true 2
abbrev W := L.D.z true true 3

abbrev F := L.D.A false true
abbrev F₀ := L.D.A false false
abbrev H := L.D.A true true
abbrev H₀ := L.D.A true false
abbrev E := L.D.W false
abbrev G := L.D.W true
abbrev Q := L.D.Q false true
abbrev P := L.D.P false
abbrev C₀ := L.D.P true

def x := (L.r - L.τ) / (L.b - L.r)
def price := (L.a - L.τ) / (L.b - L.a)
def odds := L.H₀.eval L.τ / L.G.eval L.τ
def gain := L.F.eval L.τ / (-L.F₀.eval L.τ)
def m (e : ℝ) := (e - L.b) / (e - L.τ)
def n (e : ℝ) := (e - L.a) / (e - L.τ)
def w (e : ℝ) := (L.b - e) / (e - L.τ)
def J := (1 + L.price) * L.n L.c
def α := L.b * L.E.eval L.τ / (L.τ * L.E.eval L.b)
def κ := L.τ * L.Q.eval L.b / (L.b * L.Q.eval L.τ)
def y := (L.b - L.τ) * (derivative L.E).eval L.b / L.E.eval L.b

theorem τp : 0 < L.τ := L.first.pos
theorem τr : L.τ < L.r := L.first.right 1 (by decide) (by decide)
theorem ra : L.r < L.a := L.low.left 1 (by decide) (by decide)
theorem aρ : L.a < L.ρ := L.low.before false true 0 (by decide) (by decide)
theorem ρη : L.ρ < L.η := L.valid.bands false true true false 0 0 (by decide)
theorem ηξ : L.η < L.ξ := L.valid.order true 0
theorem ξπ : L.ξ < L.π := L.valid.bands true true false true 0 1 (by decide)
theorem πb : L.π < L.b := L.mid.after false true 1 (by decide) (by decide)
theorem bs : L.b < L.s := L.mid.right 3 (by decide) (by decide)
theorem su : L.s < L.u := L.low₃.left 3 (by decide) (by decide)
theorem uA : L.u < L.A :=
  (L.low₃.before false false 1 (by decide) (by decide)).trans
    (L.valid.bands false false true true 1 1 (by decide))
theorem Av : L.A < L.v := L.high₃.after true true 1 (by decide) (by decide)
theorem vl : L.v < L.l := L.high₃.right 7 (by decide) (by decide)
theorem lp : L.l < L.p := L.low₇.left 7 (by decide) (by decide)
theorem pW : L.p < L.W :=
  (L.low₇.before false false 3 (by decide) (by decide)).trans
    (L.valid.bands false false true true 3 3 (by decide))
theorem Wq : L.W < L.q := L.high₇.after true true 3 (by decide) (by decide)
theorem qz : L.q < L.z := L.high₇.right 8 (by decide) (by decide)
theorem ac : L.a < L.c := L.low.right 2 (by decide) (by decide)
theorem cb : L.c < L.b := L.mid.left 2 (by decide) (by decide)
theorem vd : L.v < L.d := L.high₃.right 4 (by decide) (by decide)
theorem vh : L.v < L.h := L.high₃.right 5 (by decide) (by decide)
theorem hj : L.h < L.j := L.valid.mono 5 6 (by decide) (by decide) (by decide)
theorem sB : L.s < L.B := L.valid.before true false 1 3 (by decide) (by decide)
  (by decide) (by decide)
theorem γL : L.γ < L.L₀ := L.valid.bands false true true false 2 2 (by decide)
theorem δo : L.δ < L.o := L.valid.bands false true true false 3 3 (by decide)
theorem bγ : L.b < L.γ := L.mid.before false true 2 (by decide) (by decide)
theorem bδ : L.b < L.δ := L.mid.before false true 3 (by decide) (by decide)
theorem uN : L.u < L.N := L.low₃.before true true 2 (by decide) (by decide)

theorem τa : L.τ < L.a := L.τr.trans L.ra
theorem ab : L.a < L.b := L.ac.trans L.cb
theorem rb : L.r < L.b := L.ra.trans L.ab
theorem τb : L.τ < L.b := L.τa.trans L.ab
theorem τξ : L.τ < L.ξ := L.τa.trans (L.aρ.trans (L.ρη.trans L.ηξ))
theorem bu : L.b < L.u := L.bs.trans L.su
theorem uv : L.u < L.v := L.uA.trans L.Av
theorem vp : L.v < L.p := L.vl.trans L.lp
theorem pq : L.p < L.q := L.pW.trans L.Wq
theorem bv : L.b < L.v := L.bu.trans L.uv
theorem bp : L.b < L.p := L.bv.trans L.vp
theorem bq : L.b < L.q := L.bp.trans L.pq
theorem bh : L.b < L.h := L.bv.trans L.vh
theorem bl : L.b < L.l := L.bv.trans L.vl

end Frame

end
end SPR.N9.Anchor

