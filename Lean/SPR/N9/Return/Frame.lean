import SPR.N9.Return.Width

/-!
# The final two seventh-cell marks and one eighth-cell mark
-/

namespace SPR.N9.Return

noncomputable section

open Polynomial Normal Bands
open SPR.General SPR.General.Loss

/-- Upper and lower odd axes have the same monic fourth coefficient. -/
structure Frame where
  D : Data
  valid : D.Valid
  monic : ∀ v, (D.A true v).coeff 4 = 1
  early : Pin D 7 false
  late : Pin D 7 true
  last : Pin D 8 false

theorem raw_monic {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (v : Bool) : ((raw R).A true v).coeff 4 = 1 := by
  change (edge K true v).coeff 4 = 1
  rw [edge,axial_coeff,show 2*4+Bool.toNat true = 9 by decide,coeff_top (corner_mem K v v)]
  norm_num

namespace Frame

variable (F : Frame)

abbrev y := F.early.t
abbrev m := F.late.t
abbrev q := F.last.t

abbrev r := F.D.w 1
abbrev c := F.D.w 2
abbrev s := F.D.w 3
abbrev d := F.D.w 4
abbrev h := F.D.w 5
abbrev j := F.D.w 6
abbrev l := F.D.w 7
abbrev z := F.D.w 8

abbrev α := F.D.z false false 0
abbrev i := F.D.z false false 1
abbrev k := F.D.z false false 2
abbrev n := F.D.z false false 3
abbrev η := F.D.z true false 0
abbrev B := F.D.z true false 1
abbrev L := F.D.z true false 2
abbrev o := F.D.z true false 3
abbrev ξ := F.D.z true true 0
abbrev A := F.D.z true true 1
abbrev N := F.D.z true true 2
abbrev W := F.D.z true true 3

theorem rp : 0 < F.r := F.valid.wpos 1 (by decide) (by decide)
theorem rc : F.r < F.c := F.valid.mono 1 2 (by decide) (by decide) (by decide)
theorem cs : F.c < F.s := F.valid.mono 2 3 (by decide) (by decide) (by decide)
theorem sd : F.s < F.d := F.valid.mono 3 4 (by decide) (by decide) (by decide)
theorem dh : F.d < F.h := F.valid.mono 4 5 (by decide) (by decide) (by decide)
theorem hj : F.h < F.j := F.valid.mono 5 6 (by decide) (by decide) (by decide)
theorem jl : F.j < F.l := F.valid.mono 6 7 (by decide) (by decide) (by decide)
theorem lz : F.l < F.z := F.valid.mono 7 8 (by decide) (by decide) (by decide)
theorem ly : F.l < F.y := F.early.left 7 (by decide) (by decide)
theorem yn : F.y < F.n := F.early.before false false 3 (by decide) (by decide)
theorem nW : F.n < F.W := F.valid.bands false false true true 3 3 (by decide)
theorem Wm : F.W < F.m := F.late.after true true 3 (by decide) (by decide)
theorem mz : F.m < F.z := F.late.right 8 (by decide) (by decide)
theorem zq : F.z < F.q := F.last.left 8 (by decide) (by decide)
theorem qo : F.q < F.o := F.last.before true false 3 (by decide) (by decide)

theorem αp : 0 < F.α := F.valid.zpos false false 0
theorem αη : F.α < F.η := F.valid.bands false false true false 0 0 (by decide)
theorem ηξ : F.η < F.ξ := F.valid.order true 0
theorem ξi : F.ξ < F.i := F.valid.bands true true false false 0 1 (by decide)
theorem iA : F.i < F.A := F.valid.bands false false true true 1 1 (by decide)
theorem AB : F.A < F.B := F.valid.order true 1
theorem Bk : F.B < F.k := F.valid.bands true false false false 1 2 (by decide)
theorem kL : F.k < F.L := F.valid.bands false false true false 2 2 (by decide)
theorem LN : F.L < F.N := F.valid.order true 2
theorem Nl : F.N < F.l :=
  F.valid.after true true 2 7 (by decide) (by decide) (by decide) (by decide)
theorem Ah : F.A < F.h :=
  F.valid.after true true 1 5 (by decide) (by decide) (by decide) (by decide)
theorem hL : F.h < F.L :=
  F.valid.before true false 2 5 (by decide) (by decide) (by decide) (by decide)
theorem dk : F.d < F.k :=
  F.valid.before false false 2 4 (by decide) (by decide) (by decide) (by decide)

end Frame
end
end SPR.N9.Return

