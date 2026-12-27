import SPR.N8.Infinity.Moving

/-!
# Polynomial identity for projective coefficient comparisons

Specialize either homogeneous argument to one. The identity was
proved off x+y = 0, so agreement on the positive ray suffices to give
an identity in the real polynomial ring, including the excluded point.
-/

namespace SPR.N8.Infinity.Model

open Polynomial

noncomputable section

variable (M : Model)

/-- The first sheet, retaining its three repeated factors. -/
def sheet₀ (p q : ℝ[X]) :=
  (p + C M.chart.g * q) ^ 2 * (p + C M.chart.F * q) ^ 2 * (p + C M.chart.H * q) ^ 2 * (p +
      C M.β * q)

/-- The second sheet, retaining the quadratic itself. -/
def sheet₁ (p q : ℝ[X]) :=
  (p - C M.chart.Y * q) ^ 2 * (p - C M.chart.Z * q) ^ 2 *
    ((p + C M.γ * q) * (p ^ 2 + C (2 * M.n) * p * q + C M.N * q ^ 2))

/-- The first width raised to homogeneous degree four. -/
def widthPoly (p q : ℝ[X]) :=
  let a := p+q
  let b := C M.v*p + C M.i*q
  a * (C (M.D.coeff 0) * a ^ 3 + C (M.D.coeff 1) * b * a ^ 2 +
    C (M.D.coeff 2) * b ^ 2 * a + C (M.D.coeff 3) * b ^ 3) + C (M.D.coeff 4) * b ^ 4

/-- The width including the first weak cubic and the positive scale. -/
def widthSide (p q : ℝ[X]) :=
  C M.scale * (p * q * (p + C M.chart.O * q)) * M.widthPoly p q

/-- The two orientations will use first and third coefficients only. -/
theorem polynomial_identity {p q : ℝ[X]}
    (h : ∀ t : ℝ, 0 < t → p.eval t + q.eval t ≠ 0) :
    M.sheet₀ p q - M.sheet₁ p q = M.widthSide p q := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro t ht
  simp only [Set.mem_setOf_eq,sheet₀,sheet₁,widthSide,widthPoly,eval_add,eval_sub,
    eval_mul,eval_pow,eval_C]
  exact M.identity (h t ht)

theorem forward : M.sheet₀ X 1 - M.sheet₁ X 1 = M.widthSide X 1 := by
  apply M.polynomial_identity
  intro t ht
  rw [eval_X,eval_one]
  exact (add_pos ht zero_lt_one).ne'

theorem backward : M.sheet₀ 1 X - M.sheet₁ 1 X = M.widthSide 1 X := by
  apply M.polynomial_identity
  intro t ht
  rw [eval_X,eval_one]
  exact (add_pos zero_lt_one ht).ne'

end
end SPR.N8.Infinity.Model

namespace SPR.N8.Infinity.Coeff

open Polynomial

private theorem prod (P Q : ℝ[X]) (n : ℕ) :
    (P * Q).coeff n = ∑ i ∈ Finset.range (n + 1), P.coeff i * Q.coeff (n - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ P.coeff i * Q.coeff j) n]

theorem first (p q : ℝ[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [prod]
  norm_num [Finset.sum_range_succ]

theorem second (p q : ℝ[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [prod]
  norm_num [Finset.sum_range_succ]

theorem third (p q : ℝ[X]) :
    (p * q).coeff 3 = p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [prod]
  norm_num [Finset.sum_range_succ]

end SPR.N8.Infinity.Coeff
