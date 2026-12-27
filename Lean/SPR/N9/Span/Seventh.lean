import SPR.N9.Span.Descent

/-!
# The seventh coefficient orders the sum of the two centres
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)


open SPR.N8.Twin

theorem lead : L.Q.coeff 8 = L.intercept :=
  (L.valid.lead_eq false true).trans L.intercept_eq.symm

theorem seventh : L.Q.coeff 7 ≤ L.R.coeff 7 := by
  have he : L.Q + L.D.P false * L.W = L.R := by
    unfold R Q W Data.Q Data.W
    ring
  have hs := mul_nonneg L.cubic_pos.le (L.valid.widths false 4)
  rw [← he,coeff_add,show 7 = 3+4 by rfl,
    coeff_mul_add_eq_of_natDegree_le L.valid.lo L.W_degree]
  exact le_add_of_nonneg_right hs

namespace Residual
variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem equal_lead : p.coeff 4 = L.intercept := h.top.trans L.intercept_eq.symm

theorem fitted (S : Prism.Split p) (t : ℝ) :
    L.Q.eval t = L.Q.coeff 8*S.A.val t*S.B.val t*(L.v-t)^2*(L.u-t)^2 := by
  rw [L.lead,← h.equal_lead,h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,
    eval_X,eval_C,eval_C,S.equation]
  ring

theorem ordered (S : Prism.Split p) :
    L.a + L.b + L.x + L.y ≤ S.A.m + S.B.m + L.u + L.v := by
  have hs := L.seventh
  rw [coefficient S.A S.B L.u L.v (h.fitted S),L.square_terms.next,L.lead] at hs
  apply (mul_le_mul_iff_right₀ L.intercept_pos).mp
  linarith only [hs]

end Residual

end
end SPR.N9.Span.Layout

