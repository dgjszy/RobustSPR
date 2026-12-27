import SPR.N9.PeakCone.Charge

/-!
# Closing the scalar peak argument with the two physical probes
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Peak
variable (P : Peak)

theorem share (h : P.AtPeak) (w : P.Window) (hl : P.l ≤ 10) (i : Fin 5) :
    P.r i*P.T i (P.l-P.δ) ≤ P.base * (P.r i*P.fee (m i) P.l) +
      if i = 0 then P.r 0 * P.diff P.l else 0 := by
  by_cases hz : i = 0
  · subst i
    rw [if_pos rfl, Params.diff]
    change P.r 0*_ ≤ P.base*(P.r 0*P.fee 4 P.l) + _
    have ht : P.T 0 (P.l-P.δ) ≤ total 4 P.a P.e P.l := by
      rcases le_or_gt (P.T 0 (P.l-P.δ)) 0 with hu | hu
      · exact hu.trans (P.total_pos h).le
      exact (P.expenses hu).1
    linarith only [mul_le_mul_of_nonneg_left ht (P.r0 0)]
  rw [if_neg hz, add_zero,mul_left_comm P.base]
  apply mul_le_mul_of_nonneg_left _ (P.r0 i)
  rcases le_or_gt (P.T i (P.l-P.δ)) 0 with ht | ht
  · exact ht.trans (mul_nonneg P.bp (P.fee_pos _ P.lp.le).le)
  obtain ⟨hm,hu⟩ := P.active (sub_nonneg.mpr P.δl) (sub_le_self _ P.δ0) ht
  have hne : m i ≠ 4 := by unfold m; omega
  exact hu.trans ((div_le_iff₀ (P.fee_pos _ P.lp.le)).mp (P.under w hl hm hne))

theorem impossible (h : P.AtPeak) (hf : P.Reflected)
    (hj : (P.g-P.p)*(P.g+P.l)^2 > (P.g-1)^3 → P.l ≤ 10 → P.r 0 ≤ P.ceiling) :
    False := by
  have w := P.bounds h
  have hl := P.gain h hf
  obtain ⟨m,hm,hr⟩ := P.initial h
  obtain ⟨_,ha,hd,hd'⟩ := P.surplus w hl hm hr
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => P.share h w hl i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at hs
  refine P.U0.not_ge ((P.paid h).trans (hs.trans (le_trans ?_ (P.majorant w ha))))
  exact add_le_add (mul_le_of_le_one_right P.bp h.budget)
    (mul_le_mul (hj (P.root_cost h) hl) hd' hd.le P.ceiling_pos.le)

end Peak

end
end SPR.N9.PeakCone
