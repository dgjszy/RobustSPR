import SPR.N9.Spur.Data
import SPR.N8.Five.Residual

/-!
# The original rows for both terminal patterns
-/

namespace SPR.N9.Spur

noncomputable section


open Polynomial Bands Shift

/-- In the last two positions either use 6,7 or 7,7 before dropping the weak zero. -/
structure Source (b : Bool) where
  D : Shift.Data
  valid : D.Valid
  start : Pin D 1 true
  early : Pin D 2 false
  mid : Pin D 4 false
  mid₂ : Pin D 4 true
  late : Pin D 5 false
  last : Pin D 5 true
  left : Pin D (if b then 7 else 6) false
  right : Pin D 7 true

namespace Source

variable {b : Bool} (B : Source b)

abbrev ε := B.D.z false true 0
abbrev τ := B.start.t
abbrev a := B.early.t
abbrev u := B.mid.t
abbrev v := B.mid₂.t
abbrev x := B.late.t
abbrev y := B.last.t
abbrev m := B.left.t
abbrev p := B.right.t
abbrev r := B.D.w 2
abbrev c := B.D.w 3
abbrev s := B.D.w 4
abbrev d := B.D.w 5
abbrev h := B.D.w 6
abbrev j := B.D.w 7
abbrev l := B.D.w 8

theorem ep : 0 < B.ε := B.valid.zpos false true 0
theorem et : B.ε < B.τ := B.start.after false true 0 (by decide) (by decide)
theorem tr : B.τ < B.r := B.start.right 2 (by decide) (by decide)
theorem ra : B.r < B.a := B.early.left 2 (by decide) (by decide)
theorem ac : B.a < B.c := B.early.right 3 (by decide) (by decide)
theorem cs : B.c < B.s := B.valid.mono 3 4 (by decide) (by decide) (by decide)
theorem su : B.s < B.u := B.mid.left 4 (by decide) (by decide)
theorem uv : B.u < B.v :=
  (B.mid.before false false 2 (by decide) (by decide)).trans
    (B.mid₂.after false false 2 (by decide) (by decide))
theorem vd : B.v < B.d := B.mid₂.right 5 (by decide) (by decide)
theorem dx : B.d < B.x := B.late.left 5 (by decide) (by decide)
theorem xy : B.x < B.y :=
  (B.late.before true false 2 (by decide) (by decide)).trans
    (B.last.after true false 2 (by decide) (by decide))
theorem yh : B.y < B.h := B.last.right 6 (by decide) (by decide)
theorem hj : B.h < B.j := B.valid.mono 6 7 (by decide) (by decide) (by decide)
theorem jp : B.j < B.p := B.right.left 7 (by decide) (by decide)
theorem pl : B.p < B.l := B.right.right 8 (by decide) (by decide)
theorem hm : B.h < B.m := B.left.left 6 (by decide) (by cases b <;> decide)
theorem mp : B.m < B.p := by
  cases b
  · exact (B.left.right 7 (by decide) (by decide)).trans B.jp
  exact (B.left.before false false 3 (by decide) (by decide)).trans
    (B.right.after false false 3 (by decide) (by decide))

def layout : SPR.N8.Five.Layout :=
  ⟨B.τ - B.ε,B.r - B.ε,B.a - B.ε,B.c - B.ε,B.s - B.ε,B.u - B.ε,B.v - B.ε,B.d - B.ε,
    B.x - B.ε,B.y - B.ε,B.h - B.ε,B.j - B.ε,B.p - B.ε,B.l - B.ε,B.m - B.ε,
    sub_pos.mpr B.et,
    sub_lt_sub_right B.tr _, sub_lt_sub_right B.ra _,
    sub_lt_sub_right B.ac _, sub_lt_sub_right B.cs _,
    sub_lt_sub_right B.su _, sub_lt_sub_right B.uv _,
    sub_lt_sub_right B.vd _, sub_lt_sub_right B.dx _,
    sub_lt_sub_right B.xy _, sub_lt_sub_right B.yh _,
    sub_lt_sub_right B.hj _, sub_lt_sub_right B.jp _,
    sub_lt_sub_right B.pl _, sub_lt_sub_right B.hm _,
    sub_lt_sub_right B.mp _⟩

end Source

end
end SPR.N9.Spur

