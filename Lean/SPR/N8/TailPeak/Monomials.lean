import SPR.N8.TailPeak.Frame

/-!
# Ordinary width monomials with their physical signs
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Frame

variable (F : Frame)

def even (i : Fin 5) (z : ℝ) :=
  F.δ * F.E.coeff i * (((z - F.r) * (z - F.s) * (z - F.h) * (F.l - z)) * z ^ i.val)

def odd (i : Fin 5) (z : ℝ) :=
  F.γ * F.D.coeff i * (((z - F.c) * (z - F.d) * (z - F.j)) * z ^ i.val)

theorem evenSum (z : ℝ) : (∑ i, F.even i z) = -(F.δ * F.X z * F.E.eval z) := by
  rw [eval_eq_sum_range' (show F.E.natDegree < 5 from Nat.lt_succ_of_le F.ew.degree),
    ← Fin.sum_univ_eq_sum_range,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold even Layout.X
  ring

theorem oddSum (z : ℝ) : (∑ i, F.odd i z) = -(F.γ * core F.toLayout z * F.D.eval z) := by
  rw [eval_eq_sum_range' (show F.D.natDegree < 5 from Nat.lt_succ_of_le F.dw.degree),
    ← Fin.sum_univ_eq_sum_range,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold odd core
  ring

theorem difference :
    (fun z => F.S F.L z - (∑ i, F.even i z) - ∑ i, F.odd i z) = F.K := by
  funext z
  rw [F.evenSum,F.oddSum,K]
  ring

end Frame

end
end SPR.N8.TailPeak
