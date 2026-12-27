import SPR.N9.EndPair.Degree
import SPR.N9.EndPair.Turn

/-!
# Leading readings including the divided contact at zero
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

def κ := (C.F true).coeff 4
def θ := (C.H true).coeff 4
def hi := C.Xw.coeff 4
def lo := (C.A.P true).coeff 4
def μ := -(C.H false).coeff 3

theorem Fp (u : Bool) : 0 < (C.F u).coeff 4 := by
  rw [F,A,Data.flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
  rw [Bool.not_false,Split.edge_eval]
  simp only [zero_sub]
  have f (j : Fin 4) : 0 < C.M.D.z true u j :=
    C.M.z0.ge.trans_lt (C.M.bands false false true u 0 j (by simp [level]))
  have := f 0
  have := f 1
  have := f 2
  have := f 3
  have := C.M.top true u
  rw [neg_mul_neg,mul_assoc _ (-_) (-_),neg_mul_neg]
  positivity

theorem θp : 0 < C.θ := by
  rw [θ,H,A,Data.flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
  have hz := C.M.root false false 0
  rw [C.M.z0] at hz
  exact hz.symm.trans_lt (C.gap false le_rfl)

theorem H3 : (C.H false).coeff 3 = C.M.G.eval 0 := by
  rw [H,A,Data.flip,coeff_reflect,show revAt 4 3 = 1 by rfl,Bool.not_true,C.M.low,
    coeff_X_mul,coeff_zero_eq_eval_zero]

theorem Vtop : C.Vw.coeff 5 = C.lo := coeff_X_mul _ _

theorem top_zero (ht : C.M.t 0 = 0) : (C.sheet false false).coeff 8 = 0 := by
  have h := C.M.lower 0 (by cases C.late <;> decide)
  rw [show choice true ((route C.late).cell (0 : Fin 10)) = false by
    cases C.late <;> decide] at h
  rw [ht,eval_add,eval_mul,eval_mul] at h
  erw [C.corner,coeff_add,coeff_mul_add_eq_of_natDegree_le C.X4 (C.edge false false),
    coeff_mul_add_eq_of_natDegree_le C.V5 C.cubic,C.H3,C.Vtop]
  simp only [lo,Xw,A,Data.flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
  rw [add_comm]
  exact h

end Chart

end
end SPR.N9.EndPair
