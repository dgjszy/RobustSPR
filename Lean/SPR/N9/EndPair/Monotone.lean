import SPR.N9.EndPair.Layout

/-!
# Only one true root may be infinite
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

def live (e u : Bool) (k : Fin 4) : Prop := e = false ∨ u = true ∨ k < 3
instance (e u : Bool) (k : Fin 4) : Decidable (live e u k) := by unfold live; infer_instance

theorem src (e u : Bool) (k : Fin 4) (h : live e u k) :
    0 < C.M.D.z (!e) u k.rev := by
  rcases eq_or_ne (level (!e) k.rev) 1 with hx|hx
  · have he : e = true ∧ k = 3 := by
      cases e <;> fin_cases k <;> first | decide | contradiction
    obtain ⟨rfl,rfl⟩ := he
    have hu : u = true := by cases u <;> first | rfl | exact absurd h (by decide)
    subst u
    exact C.M.z0.symm.trans_lt (C.M.order false 0)
  rw [← C.M.z0]
  apply C.M.bands
  change 1 < level (!e) k.rev
  unfold level at *
  omega

theorem zp (e u : Bool) (k : Fin 4) (h : live e u k) :
    0 < C.A.z e u k := inv_pos.mpr (C.src e u k h)

theorem wp (i : ℕ) (hl : 1 ≤ i) (hr : i ≤ 8) : 0 < C.A.w i :=
  inv_pos.mpr (C.M.wp _ (by omega) (by omega))

theorem band (e u f v : Bool) (k n : Fin 4) (hn : live f v n)
    (hk : level e k < level f n) :
    C.A.z e u k < C.A.z f v n := by
  have h := C.M.bands (!f) v (!e) u n.rev k.rev (by
    have := Shift.invert_level e k
    have := Shift.invert_level f n
    omega)
  exact (inv_lt_inv₀ ((C.src f v n hn).trans h) (C.src f v n hn)).mpr h

theorem wm (i j : ℕ) (h : 1 ≤ i) (k : i < j) (l : j ≤ 8) : C.A.w i < C.A.w j :=
  (inv_lt_inv₀ (C.M.wp (9-i) (by omega) (by omega))
    (C.M.wp (9-j) (by omega) (by omega))).mpr
    (C.M.wm _ _ (by omega) (by omega) (by omega))

end Chart

end
end SPR.N9.EndPair
