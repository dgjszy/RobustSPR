import SPR.N9.Spur.Actual
import SPR.N9.Shift.Chords

/-!
# The two selected rows of the initial chord
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial Bands Ratio
open SPR.N9.Spur (Source)

variable (B : Source true) (b : Shift.Pin B.D 2 true)


theorem ab : B.a < b.t :=
  (B.early.before true true 0 (by decide) (by decide)).trans
    (b.after true true 0 (by decide) (by decide))

theorem bc : b.t < B.c := b.right 3 (by decide) (by decide)
theorem bv : b.t < B.v := (bc B b).trans (B.cs.trans (B.su.trans B.uv))
theorem bd : b.t < B.d := (bv B b).trans B.vd
theorem bx : b.t < B.x := (bd B b).trans B.dx
theorem by' : b.t < B.y := (bx B b).trans B.xy

theorem at' (B : Source true) : B.D.z true false 0 < B.τ :=
  B.start.after true false 0 (by decide) (by decide)

theorem bi : b.t < B.D.z true false 1 :=
  (bc B b).trans (B.valid.before true false 1 3 (by decide) (by decide) (by decide) (by decide))

theorem iv (B : Source true) : B.D.z true false 1 < B.v :=
  B.mid₂.after true false 1 (by decide) (by decide)

theorem ky (B : Source true) : B.D.z true false 2 < B.y :=
  B.last.after true false 2 (by decide) (by decide)

theorem a₀ (B : Source true) : B.τ < B.a := B.tr.trans B.ra

theorem Wp : 0 < (B.D.W true).eval b.t := B.valid.pos true _ b.pos

theorem Wg : 0 ≤ growth B.a b.t (B.D.W true) :=
  change_nonneg (B.valid.pos true _ B.early.pos)
    (B.valid.width_mono true B.early.pos (ab B b).le)

end
end SPR.N9.Initial

