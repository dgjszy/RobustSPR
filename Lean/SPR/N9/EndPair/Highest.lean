import SPR.N9.EndPair.Factors
import SPR.N9.EndPair.Turn

/-!
# A contact at zero forces the residual affine factor to increase
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem μp : 0 < C.μ := by
  have ht : 0 < (C.H false).eval 0 := C.initial true false
  rw [C.H_fact] at ht
  simp only [eval_mul,eval_C,eval_sub,eval_X,zero_sub] at ht
  have ha := C.zp true false 0 (by decide)
  have hb := C.zp true false 1 (by decide)
  have hc := C.zp true false 2 (by decide)
  rw [neg_mul_neg,mul_neg,neg_mul_neg] at ht
  exact pos_of_mul_pos_left ht (mul_pos (mul_pos ha hb) hc).le

theorem upper_top : 0 < (C.sheet true true).coeff 9 := by
  have hd : (C.Xw*C.F true).natDegree ≤ 8 :=
    natDegree_mul_le.trans (Nat.add_le_add C.X4 (C.edge false true))
  erw [C.corner,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide)),zero_add,
    coeff_mul_add_eq_of_natDegree_le C.V5 (C.edge true true),C.Vtop]
  exact mul_pos (C.lead true) C.θp

theorem falling (ht : C.M.t 0 = 0) : C.Lp.coeff 16 < 0 := by
  have h : (C.F false*C.H false).coeff 7 < 0 := by
    have hd : (C.F false).natDegree ≤ 4 := C.edge false false
    rw [show 7 = 4 + 3 by decide, coeff_mul_add_eq_of_natDegree_le hd C.cubic]
    exact mul_neg_of_pos_of_neg (C.Fp false) (neg_pos.mp C.μp)
  have hs := coeff_mul_add_eq_of_natDegree_le C.small7 C.upper9
  have hl := coeff_mul_add_eq_of_natDegree_le C.large8 C.lower8
  norm_num only at hs hl
  rw [C.cross, coeff_add, hs, hl, C.top_zero ht, mul_zero, add_zero]
  exact mul_neg_of_neg_of_pos h C.upper_top

end Chart

end
end SPR.N9.EndPair
