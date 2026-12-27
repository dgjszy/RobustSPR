import SPR.N9.EndPair.Interlace

/-!
# The three full edges and the exceptional cubic
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem deg (e : Bool) : (C.A.P e).natDegree ≤ 4 :=
  natDegree_reflect_le.trans (max_le le_rfl (C.M.deg _))

theorem edge (e u : Bool) : (C.A.A e u).natDegree ≤ 4 :=
  natDegree_reflect_le.trans (max_le le_rfl (C.M.edge _ _))

theorem lead (e : Bool) : 0 < (C.A.P e).coeff 4 := by
  rw [A,Data.flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
  exact C.M.start _

theorem initial (e u : Bool) : 0 < (C.A.A e u).eval 0 := by
  rw [A,← coeff_zero_eq_eval_zero,Data.flip,coeff_reflect,show revAt 4 0 = 4 by rfl]
  exact C.M.top _ _

theorem cubic : (C.H false).natDegree ≤ 3 := by
  have h : (C.H false).coeff 4 = 0 := by
    rw [H,A,Data.flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
    exact C.M.z0 ▸ C.M.root false false 0
  have hd : (C.H false).natDegree ≤ 4 := C.edge true false
  by_contra hn
  rw [← show (C.H false).natDegree = 4 by omega,← leadingCoeff] at h
  exact C.initial true false |>.ne' (by rw [show C.A.A true false = 0 from leadingCoeff_eq_zero.mp h];simp)

theorem root (e u : Bool) (k : Fin 4) (h : live e u k) :
    (C.A.A e u).eval (C.A.z e u k) = 0 := by
  rw [A,Data.flip,reflected (C.M.edge _ _) (C.src _ _ _ h),C.M.root,mul_zero]

theorem widths (e : Bool) (k : ℕ) : 0 ≤ (C.A.W e).coeff k := by
  rw [A,Data.flip_width,coeff_reflect]
  exact C.M.widths _ _

theorem zero : (C.A.W false).eval 0 = 0 := by
  rw [A,Data.flip_width,← coeff_zero_eq_eval_zero,coeff_reflect,
    show revAt 4 0 = 4 by rfl,Data.W,coeff_sub]
  exact sub_eq_zero.mpr ((C.M.monic true).trans (C.M.monic false).symm)

end Chart

end
end SPR.N9.EndPair
