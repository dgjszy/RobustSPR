import SPR.N9.PeakCone.Data

/-!
# Paying the extra ninth-order factor by the odd first derivative
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Peak
variable (P : Peak)

theorem odd_lower (h : P.AtPeak) :
    P.U+P.δ*(P.α+P.l*P.v+∑ i, P.r i*P.D i) ≤ P.Q := by
  rw [h.first,Q,Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have hb : 0 ≤ P.basic i := by
    have := P.g2 h
    fin_cases i <;> norm_num [basic,n] <;> linarith
  rw [mul_left_comm, debt]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg P.δ]) (P.s0 i)

theorem paid (h : P.AtPeak) : P.U ≤ ∑ i, P.r i*P.T i (P.l-P.δ) := by
  have hv := mul_pos P.lp (P.vp h)
  have h1 := (P.odd_lower h).trans h.second
  unfold T at h1 ⊢
  simp only [sub_mul,mul_add,mul_sub,mul_left_comm (P.r _) P.δ,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib] at h1
  have ha : 0 < P.α := by linarith [P.α0,P.ap]
  linarith only [h1,mul_nonneg P.δ0 (add_pos ha hv).le]

theorem paid_right (h : P.AtPeak) (w : P.Window) (hl : 10 < P.l) :
    P.U+2*P.a*P.δ ≤ P.Q := by
  have hp : P.p < P.l := by unfold p; linarith [w.cap,w.high]
  have hs : 0 ≤ ∑ i, P.r i*(P.l+P.D i) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (P.r0 i)
    unfold D
    linarith [P.k0,Nat.cast_nonneg (α := ℝ) (m i)]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at hs
  have hx : 2*P.a ≤ P.α+P.l*P.v+∑ i, P.r i*P.D i := by
    linarith only [hs,P.α0,mul_lt_mul_of_pos_left h.value P.lp]
  apply le_trans _ (P.odd_lower h)
  linarith only [mul_le_mul_of_nonneg_left hx P.δ0]

end Peak

end
end SPR.N9.PeakCone
