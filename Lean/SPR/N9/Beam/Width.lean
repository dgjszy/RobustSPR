import SPR.N9.Beam.Jet
import SPR.N9.Laurent.Mean

/-!
# A width in the reciprocal chart is bounded by its mean exponent
-/

namespace SPR.N9.Beam

noncomputable section


open Polynomial SPR.N8
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (mean)
open SPR.N8.Tail56.Price (coeff exponent values)

/-- This is the only place where the upper exponent four is used. -/
theorem four_monomials (i : Fin 5) {x : ℝ} (hx : 0 ≤ x) :
    (1 - 4 * x) * ((1 + x) ^ i.val - 1) ≤ x * (4 - (exponent i : ℝ)) := by
  fin_cases i <;> norm_num [exponent] <;>
    nlinarith only [pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5]

variable {E : ℝ[X]} {u v m : ℝ}

/-- Exactly the ordinary width at both points and its derivative at the right one. -/
theorem width_chord (h : Width E) (hv : 0 < v)
    (hm : 1 ≤ m) (hv' : m * u = v) :
    E.eval v ≤ m ^ 4 * E.eval u ∧
    (1 - 4 * (m - 1)) * (m ^ 4 * E.eval u - E.eval v) ≤
      (m - 1) * (4 * E.eval v - v * E.derivative.eval v) := by
  have ha : m ^ 4 * E.eval u = ∑ i, Tail56.Price.coeff E i * v ^ exponent i * m ^ i.val := by
    rw [← (values h.degree u).1,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hv',mul_pow]
    fin_cases i <;> norm_num [exponent] <;> ring
  have hn (i : Fin 5) : 0 ≤ Tail56.Price.coeff E i * v ^ exponent i :=
    mul_nonneg (h.coeff _) (pow_nonneg hv.le _)
  rw [ha,← (values h.degree v).1,← (values h.degree v).2]
  constructor
  · exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (hn i) (one_le_pow₀ hm)
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he := four_monomials i (sub_nonneg.mpr hm)
  rw [add_sub_cancel] at he
  linarith only [mul_le_mul_of_nonneg_left he (hn i)]

end
end SPR.N9.Beam

