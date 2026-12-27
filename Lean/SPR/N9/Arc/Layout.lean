import SPR.N9.Normal.Chords
import SPR.N9.Ratio.Bounds
import SPR.N9.Tangent.Reading

/-!
# Four lower contacts and one early pair
-/

namespace SPR.N9.Arc

noncomputable section

open Normal Polynomial

structure Layout where
  D : Data
  valid : D.Valid
  first : Pin D 0 true
  low : Pin D 1 false
  high : Pin D 1 true
  mid : Pin D 4 false
  mid' : Pin D 4 true
  last : Pin D 8 false

namespace Layout

variable (L : Layout)

abbrev τ := L.first.t
abbrev a := L.low.t
abbrev b := L.high.t
abbrev x := L.mid.t
abbrev y := L.mid'.t
abbrev w := L.last.t

abbrev c := L.D.w 2
abbrev d := L.D.w 4
abbrev j := L.D.w 6
abbrev z := L.D.w 8
abbrev α := L.D.z false false 0
abbrev i := L.D.z false false 1
abbrev k := L.D.z false false 2
abbrev n := L.D.z false false 3
abbrev ρ := L.D.z false true 0
abbrev p := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev δ := L.D.z false true 3
abbrev η := L.D.z true false 0
abbrev B := L.D.z true false 1
abbrev N := L.D.z true false 2
abbrev o := L.D.z true false 3

abbrev F := L.D.A false false
abbrev H := L.D.A true false
abbrev S := L.D.Q false false
abbrev E := L.D.W false
abbrev W := L.D.W true
abbrev Y := L.D.P false
abbrev T := X * L.D.P true

theorem ατ : L.α < L.τ := L.first.after false false 0 (by decide) (by decide)
theorem τa : L.τ < L.a := (L.first.right 1 (by decide) (by decide)).trans
  (L.low.left 1 (by decide) (by decide))
theorem aρ : L.a < L.ρ := L.low.before false true 0 (by decide) (by decide)
theorem ρη : L.ρ < L.η := L.valid.bands false true true false 0 0 (by decide)
theorem ηb : L.η < L.b := L.high.after true false 0 (by decide) (by decide)
theorem bc : L.b < L.c := L.high.right 2 (by decide) (by decide)
theorem cp : L.c < L.p :=
  L.valid.before false true 1 2 (by decide) (by decide) (by decide) (by decide)
theorem pi : L.p < L.i := L.valid.order false 1
theorem id₀ : L.i < L.d :=
  L.valid.after false false 1 4 (by decide) (by decide) (by decide) (by decide)
theorem dx : L.d < L.x := L.mid.left 4 (by decide) (by decide)
theorem xB : L.x < L.B := L.mid.before true false 1 (by decide) (by decide)
theorem Bk : L.B < L.k := L.valid.bands true false false false 1 2 (by decide)
theorem ky : L.k < L.y := L.mid'.after false false 2 (by decide) (by decide)
theorem yN : L.y < L.N := (L.mid'.right 5 (by decide) (by decide)).trans
  (L.valid.before true false 2 5 (by decide) (by decide) (by decide) (by decide))
theorem Nz : L.N < L.z := (L.valid.after true false 2 7 (by decide) (by decide) (by decide)
  (by decide)).trans (L.valid.mono 7 8 (by decide) (by decide) (by decide))
theorem Bγ : L.B < L.γ := L.valid.bands true false false true 1 2 (by decide)
theorem yj : L.y < L.j := L.mid'.right 6 (by decide) (by decide)
theorem jδ : L.j < L.δ :=
  L.valid.before false true 3 6 (by decide) (by decide) (by decide) (by decide)
theorem δn : L.δ < L.n := L.valid.order false 3
theorem nz : L.n < L.z :=
  L.valid.after false false 3 8 (by decide) (by decide) (by decide) (by decide)
theorem zw : L.z < L.w := L.last.left 8 (by decide) (by decide)
theorem wo : L.w < L.o := L.last.before true false 3 (by decide) (by decide)
theorem ab : L.a < L.b := L.aρ.trans (L.ρη.trans L.ηb)
theorem ci : L.c < L.i := L.cp.trans L.pi
theorem cd : L.c < L.d := L.ci.trans L.id₀
theorem xy : L.x < L.y := L.xB.trans (L.Bk.trans L.ky)
theorem bx : L.b < L.x := L.bc.trans (L.cd.trans L.dx)
theorem by₀ : L.b < L.y := L.bx.trans L.xy
theorem yw : L.y < L.w := L.yN.trans (L.Nz.trans L.zw)
theorem jz : L.j < L.z := L.jδ.trans (L.δn.trans L.nz)
theorem τb : L.τ < L.b := L.τa.trans L.ab

end Layout

end
end SPR.N9.Arc

