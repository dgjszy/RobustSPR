import SPR.N9.Menu66.Return

/-!
# Rescale the larger and smaller fees with the same positive denominator
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66
open Cross.Cone (N)
namespace Point
variable (P : Point ℝ)

set_option maxHeartbeats 2000000 in
-- This identity includes the nonnegative padding in the higher q range.
theorem fee (j : Bool) (h : P.Regular) :
    P.K j = 108*P.B^3*P.whole*(Neg66.K j P.q P.o P.i P.v P.a + P.a*P.slack) := by
  have hv := h.np
  have hr := h.rp
  have hl := h.lp
  have hg := h.gap
  have hb := h.bp
  have hv' := h.y
  have ho := coord P h
  cases j
  · simp only [Neg66.K,Neg66.impact,Bool.false_eq_true,if_false,K,whole,N,a,i,v,o]
    norm_num
    field_simp
    ring
  simp only [Neg66.K,Neg66.impact,if_true,Neg66.pi,Neg66.phi,ho,K,whole,N]
  unfold a i v o
  norm_num
  field_simp
  ring

theorem recover (j : Bool) (h : P.Regular) (ht : 0 ≤ P.main j) :
    P.Q/P.D*(Neg66.K j P.q P.o P.i P.v P.a + P.a*P.slack) ≤
      (1+P.q)*Neg66.xi₀ P.q P.o P.i P.v P.a := by
  rw [main,signed P h,fee P j h] at ht
  norm_num [N] at ht
  rw [div_mul_eq_mul_div,div_le_iff₀ h.dp,←h.r_eq]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (pow_pos h.bp 3) h.q1) (whole_pos P h))
  linarith only [ht]

end Point

end
end SPR.N9.Menu66
