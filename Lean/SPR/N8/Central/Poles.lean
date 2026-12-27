import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Partial fractions at two external roots

The normalized quotient has fixed quadratic coefficient −1. Subtract
its value at an intermediate pole N to obtain the three-pole formula.
No factorization of the nonnegative quartic is needed.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

/-- Leading-normalized evaluation of the remaining quartic. -/
def J (p : ℝ[X]) (t : ℝ) := p.eval t / p.coeff 4

def Z (p : ℝ[X]) (z n t : ℝ) := J p t / ((t-z)*(n-t))
def G (p : ℝ[X]) (z N n t : ℝ) := Z p z n t / (N-t)
def U (p : ℝ[X]) (z n : ℝ) := J p z / (n-z)
def V (p : ℝ[X]) (z n : ℝ) := J p n / (n-z)
def C₀ (p : ℝ[X]) (z n : ℝ) := -(p.coeff 3/p.coeff 4+z+n)
def D₀ (p : ℝ[X]) (z n : ℝ) := -p.coeff 2/p.coeff 4-C₀ p z n*(-z-n)+z*n

variable {p : ℝ[X]} {z N n t : ℝ}

private theorem quartic (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4) (x : ℝ) :
    J p x = x ^ 4 + p.coeff 3 / p.coeff 4 * x ^ 3 + p.coeff 2 / p.coeff 4 * x ^ 2+
      p.coeff 1 / p.coeff 4 * x + p.coeff 0 / p.coeff 4 := by
  rw [J,eval_eq_sum_range' (show p.natDegree < 5 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  field_simp
  ring

/-- The affine remainder is determined by its values at z and n. -/
theorem expand_Z (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4) (hz : z < t) (hn : t < n) :
    Z p z n t = -t ^ 2 + C₀ p z n * t + D₀ p z n + U p z n / (t - z) + V p z n / (n - t) := by
  have h₁ := sub_pos.mpr hz
  have h₂ := sub_pos.mpr hn
  have h₃ := sub_pos.mpr (hz.trans hn)
  rw [Z,U,V,quartic hd hp,quartic hd hp,quartic hd hp]
  unfold D₀ C₀
  field_simp
  ring

def P₀ (p : ℝ[X]) (z N n : ℝ) := U p z n/(N-z)
def B₀ (p : ℝ[X]) (z N n : ℝ) := V p z n/(n-N)

/-- The two right residues have opposite signs. -/
theorem expand_G (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (hz : z < t) (ht : t < N) (hn : N < n) :
    G p z N n t = t + N - C₀ p z n + P₀ p z N n / (t - z) + Z p z n N / (N - t) -
      B₀ p z N n / (n - t) := by
  have h₁ := sub_pos.mpr hz
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr hn
  have h₄ := sub_pos.mpr (hz.trans ht)
  have h₅ := sub_pos.mpr (ht.trans hn)
  rw [G,P₀,B₀,expand_Z hd hp hz (ht.trans hn),expand_Z hd hp (hz.trans ht) hn]
  field_simp
  ring

end
end SPR.N8.Central
