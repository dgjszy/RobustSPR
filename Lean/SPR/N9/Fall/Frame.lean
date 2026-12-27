import SPR.N9.Normal.Reverse

/-!
# The central readings of all regular negative patterns
-/

namespace SPR.N9.Fall

noncomputable section


open Normal Polynomial Bands Ratio

/-- Common rows for the two physical directions of the central comparison. -/
structure Frame where
  D : Data
  valid : D.Valid
  ear : Pin D 1 false
  end3 : Pin D 3 true
  lo : Pin D 4 false
  hi : Pin D 4 true
  start5 : Pin D 5 false
  far : Pin D 7 true

namespace Frame

variable (F : Frame)

abbrev a := F.ear.t
abbrev v := F.end3.t
abbrev f := F.lo.t
abbrev g := F.hi.t
abbrev w := F.start5.t
abbrev q := F.far.t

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
abbrev ρ := F.D.z false true 0
abbrev π := F.D.z false true 1
abbrev γ := F.D.z false true 2
abbrev δ := F.D.z false true 3
abbrev η := F.D.z true false 0
abbrev B := F.D.z true false 1
abbrev L := F.D.z true false 2
abbrev o := F.D.z true false 3
abbrev ξ := F.D.z true true 0
abbrev A := F.D.z true true 1
abbrev N := F.D.z true true 2
abbrev W := F.D.z true true 3

def rev : Frame where
  D := F.D.flip
  valid := F.valid.flip
  ear := Pin.reverse F.valid (by decide) (by decide) F.far
  end3 := Pin.reverse F.valid (by decide) (by decide) F.start5
  lo := Pin.reverse F.valid (by decide) (by decide) F.hi
  hi := Pin.reverse F.valid (by decide) (by decide) F.lo
  start5 := Pin.reverse F.valid (by decide) (by decide) F.end3
  far := Pin.reverse F.valid (by decide) (by decide) F.ear

/-- Change of the lower four factors across the two middle contacts. -/
def ratio (t : ℝ) :=
  (t*(t-F.c)*(t-F.d)*(t-F.η))/((t-F.r)*(t-F.s)*(t-F.α)*(t-F.i))

def Falls : Prop := F.ratio F.g ≤ F.ratio F.f

end Frame

end
end SPR.N9.Fall

