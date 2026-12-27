import SPR.N9.Origin.Translate
import SPR.N8.Vertical.Layout

/-!
# The eight physical readings of the two shifted charts
-/

namespace SPR.N9.Interval

noncomputable section


open Polynomial Bands Ratio Shift

/-- The two intervening marks also record the true edges at the next two poles. -/
structure Source where
  D : Data
  valid : D.Valid
  low : Pin D 3 false
  high : Pin D 3 true
  mid : Pin D 4 false
  mid₂ : Pin D 4 true
  near : Pin D 5 false
  far : Pin D 6 true
  late : Pin D 7 false
  last : Pin D 7 true

namespace Source

variable (B : Source)

abbrev a := B.low.t
abbrev b := B.high.t
abbrev u := B.mid.t
abbrev v := B.mid₂.t
abbrev w := B.late.t
abbrev y := B.last.t

abbrev r := B.D.w 2
abbrev c := B.D.w 4
abbrev d := B.D.w 6
abbrev j := B.D.w 8
abbrev i := B.D.w 3
abbrev s := B.D.w 5
abbrev h := B.D.w 7

abbrev ε := B.D.z false false 0
abbrev α := B.D.z false false 1
abbrev β := B.D.z false false 2
abbrev γ := B.D.z false false 3
abbrev l := B.D.z true true 0
abbrev m := B.D.z true true 1
abbrev n := B.D.z true true 2
abbrev o := B.D.z true true 3
abbrev e := B.D.z true false 1

abbrev S := B.D.Q false true
abbrev Q := B.D.Q false false
abbrev P := B.D.P true
abbrev F := B.D.A true true
abbrev H := B.D.A false false
abbrev E := B.D.W true
abbrev W := B.D.W false

theorem ep : 0 < B.ε := B.valid.zpos false false 0
theorem er : B.ε < B.r := B.valid.after false false 0 2 (by decide) (by decide)
  (by decide) (by decide)
theorem ri : B.r < B.i := B.valid.mono 2 3 (by decide) (by decide) (by decide)
theorem ia : B.i < B.a := B.low.left 3 (by decide) (by decide)
theorem aα : B.a < B.α := B.low.before false false 1 (by decide) (by decide)
theorem αm : B.α < B.m := B.valid.bands false false true true 1 1 (by decide)
theorem mb : B.m < B.b := B.high.after true true 1 (by decide) (by decide)
theorem ab : B.a < B.b := B.aα.trans (B.αm.trans B.mb)
theorem bc : B.b < B.c := B.high.right 4 (by decide) (by decide)
theorem cu : B.c < B.u := B.mid.left 4 (by decide) (by decide)
theorem ue : B.u < B.e := B.mid.before true false 1 (by decide) (by decide)
theorem eβ : B.e < B.β := B.valid.bands true false false false 1 2 (by decide)
theorem βv : B.β < B.v := B.mid₂.after false false 2 (by decide) (by decide)
theorem uv : B.u < B.v := B.ue.trans (B.eβ.trans B.βv)
theorem vs : B.v < B.s := B.mid₂.right 5 (by decide) (by decide)
theorem sd : B.s < B.d := B.valid.mono 5 6 (by decide) (by decide) (by decide)
theorem dh : B.d < B.h := B.valid.mono 6 7 (by decide) (by decide) (by decide)
theorem hw : B.h < B.w := B.late.left 7 (by decide) (by decide)
theorem wγ : B.w < B.γ := B.late.before false false 3 (by decide) (by decide)
theorem γo : B.γ < B.o := B.valid.bands false false true true 3 3 (by decide)
theorem oy : B.o < B.y := B.last.after true true 3 (by decide) (by decide)
theorem yj : B.y < B.j := B.last.right 8 (by decide) (by decide)
theorem li : B.l < B.i := B.valid.after true true 0 3 (by decide) (by decide)
  (by decide) (by decide)
theorem vn : B.v < B.n :=
  ((B.vs.trans (B.near.left 5 (by decide) (by decide))).trans
    (B.near.before false true 2 (by decide) (by decide))).trans
      (B.valid.bands false true true true 2 2 (by decide))
theorem nh : B.n < B.h := B.valid.after true true 2 7 (by decide) (by decide)
  (by decide) (by decide)

/-- No translation of the box is used. Coordinates start at the lower first even root. -/
def layout : SPR.N8.Vertical.Layout :=
  ⟨B.a - B.ε,B.b - B.ε,B.u - B.ε,B.v - B.ε,B.w - B.ε,B.y - B.ε,B.r - B.ε,B.c - B.ε,
    B.d - B.ε,B.j - B.ε,B.i - B.ε,B.s - B.ε,B.h - B.ε,B.α - B.ε,B.β - B.ε,B.γ - B.ε,
    B.l - B.ε,B.m - B.ε,B.n - B.ε,B.o - B.ε,B.e - B.ε,sub_pos.mpr B.er,
    sub_lt_sub_right B.ri _,sub_lt_sub_right B.ia _,sub_lt_sub_right B.aα _,
    sub_lt_sub_right B.αm _,sub_lt_sub_right B.mb _,sub_lt_sub_right B.bc _,
    sub_lt_sub_right B.cu _,sub_lt_sub_right B.ue _,sub_lt_sub_right B.eβ _,
    sub_lt_sub_right B.βv _,sub_lt_sub_right B.vs _,sub_lt_sub_right B.sd _,
    sub_lt_sub_right B.dh _,sub_lt_sub_right B.hw _,sub_lt_sub_right B.wγ _,
    sub_lt_sub_right B.γo _,sub_lt_sub_right B.oy _,sub_lt_sub_right B.yj _,
    (sub_lt_sub_right B.li _).le,sub_lt_sub_right B.vn _,(sub_lt_sub_right B.nh _).le⟩

end Source
end
end SPR.N9.Interval

