import SPR.N9.EndPair.Order

/-!
# The four comparisons not implied by the knot order
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem ρc : C.ρ < C.c :=
  (inv_lt_inv₀ (C.src false true 0 (by decide)) (C.M.wp 7 (by decide) (by decide))).mpr
    (C.M.xBetween true 3).1

theorem cπ : C.c < C.π :=
  (inv_lt_inv₀ (C.M.wp 7 (by decide) (by decide)) (C.src false true 1 (by decide))).mpr
    ((C.M.xBetween true 3).2 2 (by decide))

theorem Bh : C.B < C.h :=
  (inv_lt_inv₀ (C.src true false 1 (by decide)) (C.M.wp 4 (by decide) (by decide))).mpr
    ((C.M.cBetween false 1).2 2 (by decide))

theorem hL : C.h < C.L :=
  (inv_lt_inv₀ (C.M.wp 4 (by decide) (by decide)) (C.src true false 2 (by decide))).mpr
    (C.M.cBetween false 1).1

theorem lW : C.l < C.W :=
  (inv_lt_inv₀ (C.M.wp 2 (by decide) (by decide)) (C.src true true 3 (by decide))).mpr
    (C.M.cBetween true 0).1

theorem qW : C.q < C.W := C.ql.trans C.lW
theorem pq : C.p < C.q := C.pN.trans (C.Nδ.trans C.δq)
theorem γp : C.γ < C.p := C.γL.trans (C.Lw.trans (C.wj.trans C.jp))

end Chart

end
end SPR.N9.EndPair
