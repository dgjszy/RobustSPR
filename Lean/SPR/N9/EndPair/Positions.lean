import SPR.N9.EndPair.Monotone

/-!
# Transfer every strict comparison through the reciprocal
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem before (n : Fin 10) (e u : Bool) (k : Fin 4) (hn : 0 < n)
    (hc : choice (!e) ((route C.late).cell n) = u) (hk : level (!e) k.rev ≤ (route C.late).source n)
    (hl : live e u k) : C.x n < C.A.z e u k := by
  subst u
  exact (inv_lt_inv₀ (C.tp n hn) (C.src e _ k hl)).mpr
    (C.M.after n (C.tp n hn) _ _ hk)

theorem after (n : Fin 10) (e u : Bool) (k : Fin 4) (hn : 0 < n)
    (hc : choice (!e) ((route C.late).cell n) = u) (hk : (route C.late).source n < level (!e) k.rev) :
    C.A.z e u k < C.x n := by
  subst u
  have h := C.M.before n (C.tp n hn) (!e) k.rev hk
  exact (inv_lt_inv₀ ((C.tp n hn).trans h) (C.tp n hn)).mpr h

theorem left (n : Fin 10) (i : ℕ) (hn : 0 < n)
    (hl : (route C.late).cell n < 9-i) (hi : 9-i ≤ 8) : C.A.w i < C.x n := by
  have h := C.M.right n _ hl hi
  exact (inv_lt_inv₀ ((C.tp n hn).trans h) (C.tp n hn)).mpr h

theorem right (n : Fin 10) (i : ℕ) (hn : 0 < n) (hl : 1 ≤ 9-i)
    (hr : 9-i ≤ (route C.late).cell n) (hi : 1 ≤ i) : C.x n < C.A.w i :=
  (inv_lt_inv₀ (C.tp n hn) (C.M.wp _ hl (by omega))).mpr (C.M.left n _ hl hr)

theorem adjacent (e : Bool) (k : Fin 4) (h : live e (!early k) k) :
    C.A.z e (early k) k < C.A.z e (!early k) k := by
  have hc := C.M.order (!e) k.rev
  rw [show early k.rev = !early k by fin_cases k <;> decide,Bool.not_not] at hc
  have hp := C.src e _ k h
  exact (inv_lt_inv₀ (hp.trans hc) hp).mpr hc

end Chart

end
end SPR.N9.EndPair
