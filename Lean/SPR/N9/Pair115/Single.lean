import SPR.N9.Pair115.Marked

/-!
# The two early roots on the original single chart with a free unit
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

def minRadius := C.earlyRatio*(C.s-C.τ)*(C.h-C.τ)*(C.l-C.τ)*(C.w-C.τ)/(C.b-C.τ)^2

theorem bound_radius {L : Twin.Pair} {hs : C.row = 6} (hu : C.Upper hs L) :
    C.minRadius < L.val C.τ :=
  (div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr C.τb))).mpr (C.sharp hu)

theorem test_of_six (hs : C.row = 6) (U : Twin.Pair) {v : ℝ}
    (hv : C.s-C.τ < v) (hw : v^2 ≤ C.minRadius) :
    let D := C.capture hs U
    (v-(C.s-C.τ))^2 * D.headed C.r < (v-(C.r-C.τ))^2 * D.headed C.s := by
  obtain ⟨L,h,hL⟩ := C.real_live hs
  exact h.squared_test hv (hw.trans (C.bound_radius (L := L) (hs := hs) hL).le)

end
end SPR.N9.Pole44.Chart
