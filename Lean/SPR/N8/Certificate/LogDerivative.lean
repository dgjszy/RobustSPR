import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import SPR.N8.Certificate.Sparse

/-!
# A two-child nonnegativity rule for sparse polynomials

Normalize a univariate section by dividing by a freely chosen power.
The two smaller tests are its value at one and the numerator of its
derivative. No sign assumption on the original coefficients is used.
-/

namespace SPR.N8.Certificate.Sparse

open Set

variable {i n : ℕ} {z : ℝ} (x : ℕ → ℝ)

private theorem power (hz : 0 < z) (m : ℕ) :
    HasDerivAt (fun t : ℝ ↦ t ^ m) (m * z ^ m / z) z := by
  convert (hasDerivAt_id' z).pow m using 1
  cases m with
  | zero => simp
  | succ j => rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hz.ne']; simp

private theorem jet (hi : i < n) (hz : 0 < z) (m : ℕ) (p : Terms) :
    HasDerivAt (fun t ↦ value n (Function.update x i t) p)
      ((value n (Function.update x i z) (slope i m p) +
        m * value n (Function.update x i z) p) / z) z := by
  induction p with
  | nil => simpa [slope,value] using hasDerivAt_const z (0:ℝ)
  | cons a p ih =>
    obtain ⟨k,c⟩ := a
    have h := (((power hz (digit i k)).mul_const (mono n x (strip i k))).const_mul (c:ℝ))
    simp only [value,mono_update hi,slope_value]
    convert h.add ih using 1
    ring

private theorem normalized (hi : i < n) (hz : 0 < z) (m : ℕ) (p : Terms) :
    HasDerivAt (fun t ↦ value n (Function.update x i t) p / t ^ m)
      (value n (Function.update x i z) (slope i m p) / (z * z ^ m)) z := by
  convert (jet x hi hz m p).div (power hz m) (pow_pos hz m).ne' using 1
  field_simp
  ring

/-- Nonnegativity everywhere on the translated orthant. -/
def Valid (n : ℕ) (p : Terms) := ∀ x : ℕ → ℝ, (∀ j, 1 ≤ x j) → 0 ≤ value n x p

theorem branch {m : ℕ} {p : Terms} (hi : i < n) (a : Valid n (face i p))
    (b : Valid n (slope i m p)) : Valid n p := by
  intro y hy
  let f := fun t ↦ value n (Function.update y i t) p / t ^ m
  have hd (t : ℝ) (ht : t ∈ Ici (1:ℝ)) := normalized y hi (zero_lt_one.trans_le ht) m p
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have he : 1 ≤ t := interior_subset ht
    have hp := zero_lt_one.trans_le he
    rw [show deriv f t = _ from (hd t he).deriv]
    apply div_nonneg _ (mul_pos hp (pow_pos hp m)).le
    apply b
    intro j
    by_cases hj : j = i
    · subst j
      simpa using he
    · simpa [hj] using hy j
  have h₁ := a y hy
  rw [face_value y hi] at h₁
  have h₂ := hm self_mem_Ici (hy i) (hy i)
  simp only [f,one_pow,div_one,Function.update_eq_self] at h₂
  simpa using (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (hy i)) m)).mp (h₁.trans h₂)

end SPR.N8.Certificate.Sparse
