import SPR.N9.Terminal.Contradiction

/-!
# The skipped second band in the two single-end positions
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

/-- Both opening pins, with the other seven fixed in the same shifted frame. -/
structure Layout extends Terminal.Frame where
  three : Pin D 3 true
  one : Pin D 1 true
  threeL : Pin D 3 false

namespace Layout
variable (C : Layout)

abbrev b := C.three.t - C.zero

theorem πb : C.π < C.b :=
  sub_lt_sub_right (C.three.after true true 1 (by decide) (by decide)) _
theorem bs : C.b < C.s :=
  sub_lt_sub_right (C.three.right 4 (by decide) (by decide)) _

theorem signb : Signed true (C.base.eval C.b) := by
  rw [base,taylor_eval,b,sub_add_cancel]
  exact contact C.ok C.three

abbrev z := C.one.t - C.zero
abbrev a := C.threeL.t - C.zero

theorem αz : C.α < C.z :=
  sub_lt_sub_right (C.one.after true false 0 (by decide) (by decide)) _
theorem zr : C.z < C.r := sub_lt_sub_right (C.one.right 2 (by decide) (by decide)) _
theorem rη : C.r < C.η :=
  sub_lt_sub_right (C.ok.before false true 1 2 (by decide) (by decide)
    (by decide) (by decide)) _
theorem ra : C.r < C.a :=
  sub_lt_sub_right (C.threeL.left 2 (by decide) (by decide)) _
theorem ca : C.c < C.a :=
  sub_lt_sub_right (C.threeL.left 3 (by decide) (by decide)) _
theorem aξ : C.a < C.ξ :=
  sub_lt_sub_right (C.threeL.before false false 1 (by decide) (by decide)) _
theorem ωz : C.ω < C.z := C.ωα.trans C.αz
theorem zη : C.z < C.η := C.zr.trans C.rη
theorem zpos : 0 < C.z := C.origin.trans C.ωz
theorem ηu : C.η < C.u := C.ηξ.trans (C.ξπ.trans (C.πb.trans (C.bs.trans C.su)))
theorem uv : C.u < C.v := C.ui.trans (C.iK.trans C.Kv)
theorem ηv : C.η < C.v := C.ηu.trans C.uv
theorem vγ : C.v < C.γ := C.vd.trans (C.dx.trans (C.xk.trans (C.kY.trans C.Yγ)))
theorem vy : C.v < C.y := C.vγ.trans (C.γn.trans C.ny)
theorem yO : C.y < C.O := C.yj.trans (C.jp.trans (C.pN.trans (C.Nδ.trans C.δO)))

/-- The line through the readings at v and y must have positive intercept. -/
def fits (t : ℝ) : Prop :=
  (C.η-t)*(C.O-t)*C.v*C.y < C.η*C.O*((C.v-t)*(C.y-t))

end Layout

end
end SPR.N9.Relocate
