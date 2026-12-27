import SPR.N9.Terminal.Extract

/-!
# Two contacts below the skipped third cell
-/
namespace SPR.N9.FreePin
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame

structure Layout extends Terminal.Frame where
  first : Pin D 1 true
  low : Pin D 2 false
  high : Pin D 2 true

namespace Layout
variable (C : Layout)

abbrev z := C.first.t - C.zero
abbrev a := C.low.t - C.zero
abbrev b := C.high.t - C.zero

theorem αz : C.α < C.z :=
  sub_lt_sub_right (C.first.after true false 0 (by decide) (by decide)) _
theorem zr : C.z < C.r := sub_lt_sub_right (C.first.right 2 (by decide) (by decide)) _
theorem ra : C.r < C.a := sub_lt_sub_right (C.low.left 2 (by decide) (by decide)) _
theorem aρ : C.a < C.ρ :=
  sub_lt_sub_right (C.low.before true true 0 (by decide) (by decide)) _
theorem ηb : C.η < C.b :=
  sub_lt_sub_right (C.high.after false true 1 (by decide) (by decide)) _
theorem bc : C.b < C.c := sub_lt_sub_right (C.high.right 3 (by decide) (by decide)) _
theorem πi : C.π < C.i := sub_lt_sub_right (C.ok.order true 1) _
theorem zpos : 0 < C.z := C.origin.trans (C.ωα.trans C.αz)
theorem za : C.z < C.a := C.zr.trans C.ra
theorem aη : C.a < C.η := C.aρ.trans C.ρη
theorem ηπ : C.η < C.π := C.ηξ.trans C.ξπ
theorem πK : C.π < C.K := C.πi.trans C.iK
theorem Kx : C.K < C.x := C.Kv.trans (C.vd.trans C.dx)
theorem γN : C.γ < C.N := C.γn.trans (C.ny.trans (C.yj.trans (C.jp.trans C.pN)))

theorem signz : Signed true (C.base.eval C.z) := by
  rw [base,taylor_eval,z,sub_add_cancel]
  exact contact C.ok C.first

theorem signa : Signed false (C.base.eval C.a) := by
  rw [base,taylor_eval,a,sub_add_cancel]
  exact contact C.ok C.low
end Layout

end
end SPR.N9.FreePin
