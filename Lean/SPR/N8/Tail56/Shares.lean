import SPR.N8.Tail56.Readings
import SPR.N8.Tail56.Cap

/-!
# The four shares of one reflected ordinary even width
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

open Five Middle

def coeff (E : ℝ[X]) (i : Fin 5) := E.coeff (exponent i)

def share (E : ℝ[X]) (m : ℝ) (i : Fin 5) :=
  coeff E i * m ^ exponent i / E.eval m

theorem values {E : ℝ[X]} (hd : E.natDegree ≤ 4) (t : ℝ) :
    (∑ i, coeff E i * t ^ exponent i) = E.eval t ∧
    (∑ i, coeff E i * t ^ exponent i * (exponent i : ℝ)) = t * E.derivative.eval t := by
  have hh := E.natDegree_derivative_le
  rw [eval_eq_sum_range' (show E.natDegree < 5 by omega),
    eval_eq_sum_range' (show E.derivative.natDegree < 4 by omega)]
  norm_num [Fin.sum_univ_succ,coeff,exponent,Finset.sum_range_succ,coeff_derivative]
  constructor <;> ring

theorem shares (D : Data) :
    (∀ i, 0 ≤ share D.E D.m i) ∧ (∑ i, share D.E D.m i) = 1 ∧
    (∑ i, share D.E D.m i * (i.val : ℝ)) = eta D := by
  have hm := D.pm'
  have hw := D.ew.pos _ hm
  obtain ⟨h₁,h₂⟩ := values D.ew.degree D.m
  refine ⟨fun i => div_nonneg
    (mul_nonneg (D.ew.coeff _) (pow_pos hm _).le) hw.le,?_,?_⟩
  · unfold share
    rw [← Finset.sum_div,h₁,div_self hw.ne']
  have hi (i : Fin 5) : (i.val : ℝ) = 4-exponent i := by fin_cases i <;> norm_num [exponent]
  conv_lhs =>
    arg 2
    ext i
    rw [hi i]
  unfold share eta Middle.slope
  simp only [div_mul_eq_mul_div,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
    ← Finset.sum_mul,h₁,h₂]
  field_simp

end Price

end
end SPR.N8.Tail56
