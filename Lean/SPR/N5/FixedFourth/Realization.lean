import SPR.N5.FixedFourth.Embed
import SPR.General.Success.LeadingTerm

/-!
# Physical quartic for the box with fixed fourth coefficient

The numerator has the transformed even value W and odd value h - t,
rescaled by the opposite physical units. Neither depends on the
tested member or on the frequency.
-/

namespace SPR.N5.FixedFourth

open Polynomial General General.WideBoxes General.RadiusBound Proper

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (fixed : K.lower 4 = K.upper 4)

/-- The even and odd coefficients are assembled in ascending physical order. -/
def coeffs : Fin 5 → ℝ :=
  let A := (source S fixed).band
  ![K.upper 5 * S.l * A.x * (A.R + A.δ), K.lower 4 * (1 + A.J) * A.h,
    K.upper 5 * (A.R + A.δ + (A.R + 1) * A.x + A.v * (1 - A.τ) + A.J * A.h),
    K.lower 4 * (1 + A.J) / S.l, K.upper 5 * (A.R + 1 + A.J) / S.l]

def quartic : ℝ[X] := polynomial (n := 4) (coeffs S fixed)

theorem zero : 0 < (quartic S fixed).coeff 0 := by
  let A := (source S fixed).band
  change 0 < (polynomial (n := 4) (coeffs S fixed)).coeff ((0 : Fin 5) : ℕ)
  rw [polynomial_coeff]
  exact mul_pos (mul_pos (mul_pos (upper_pos K 5) S.hl) A.x_pos)
    (add_pos_of_pos_of_nonneg A.R_pos A.dh)

theorem top : 0 < (quartic S fixed).coeff 4 := by
  let A := (source S fixed).band
  change 0 < (polynomial (n := 4) (coeffs S fixed)).coeff ((4 : Fin 5) : ℕ)
  rw [polynomial_coeff]
  exact div_pos (mul_pos (upper_pos K 5)
    (add_pos_of_pos_of_nonneg (add_pos A.R_pos zero_lt_one) A.gain)) S.hl

theorem degree : (quartic S fixed).natDegree = 4 :=
  (polynomial_degree_le _).antisymm (le_natDegree_of_ne_zero (top S fixed).ne')

private theorem read (v : Fin 5 → ℝ) (u : ℝ) :
    (evenAxis (polynomial (n := 4) v)).eval u = v 0 - v 2 * u + v 4 * u^2 ∧
    (oddAxis (polynomial (n := 4) v)).eval u = v 1 - v 3 * u := by
  have hd := polynomial_degree_le (n := 4) v
  have he := evenAxis_degree_le hd
  have ho := oddAxis_degree_le hd
  let b := polynomial (n := 4) v
  have h₀ : b.coeff 0 = v 0 := polynomial_coeff v 0
  have h₁ : b.coeff 1 = v 1 := polynomial_coeff v 1
  have h₂ : b.coeff 2 = v 2 := polynomial_coeff v 2
  have h₃ : b.coeff 3 = v 3 := polynomial_coeff v 3
  have h₄ : b.coeff 4 = v 4 := polynomial_coeff v 4
  rw [eval_eq_sum_range' (show (evenAxis b).natDegree < 3 by exact Nat.lt_succ_of_le he),
    eval_eq_sum_range' (show (oddAxis b).natDegree < 2 by exact Nat.lt_succ_of_le ho)]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis, h₀, h₁, h₂, h₃, h₄]
  constructor <;> ring

theorem axes (u : ℝ) :
    let A := (source S fixed).band
    (evenAxis (quartic S fixed)).eval u = K.upper 5 * S.l * A.W (u / S.l) ∧
    (oddAxis (quartic S fixed)).eval u = K.lower 4 * (1 + A.J) * (A.h - u / S.l) := by
  let A := (source S fixed).band
  have h := read (coeffs S fixed) u
  have hl := S.hl
  dsimp only [quartic]
  rw [h.1, h.2]
  change K.upper 5 * S.l * A.x * (A.R + A.δ) -
    K.upper 5 * (A.R + A.δ + (A.R + 1) * A.x + A.v * (1 - A.τ) + A.J * A.h) * u +
    K.upper 5 * (A.R + 1 + A.J) / S.l * u^2 = K.upper 5 * S.l * A.W (u / S.l) ∧
    K.lower 4 * (1 + A.J) * A.h - K.lower 4 * (1 + A.J) / S.l * u =
      K.lower 4 * (1 + A.J) * (A.h - u / S.l)
  unfold Band.W Band.P
  constructor <;> field_simp
  ring

theorem leading {a : ℝ[X]} (ha : K.Contains a) :
    a.coeff 5 * (quartic S fixed).coeff 3 < a.coeff 4 * (quartic S fixed).coeff 4 := by
  let A := (source S fixed).band
  have h₃ : (quartic S fixed).coeff 3 = K.lower 4 * (1 + A.J) / S.l :=
    polynomial_coeff (n := 4) (coeffs S fixed) 3
  have h₄ : (quartic S fixed).coeff 4 = K.upper 5 * (A.R + 1 + A.J) / S.l :=
    polynomial_coeff (n := 4) (coeffs S fixed) 4
  have hc : a.coeff 4 = K.lower 4 :=
    ((ha.2 4).2.trans_eq fixed.symm).antisymm (ha.2 4).1
  have hu : a.coeff 5 ≤ K.upper 5 := (ha.2 5).2
  rw [hc, h₃, h₄, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right S.hl]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos (K.positive 4)
    (add_pos_of_pos_of_nonneg zero_lt_one A.gain)).le,
    mul_pos (mul_pos (K.positive 4) (upper_pos K 5)) A.R_pos]

theorem works (hs : K.Stable) {a : ℝ[X]} (ha : K.Contains a) :
    ∀ w : ℝ, 0 < ratioRe a (quartic S fixed) w := by
  apply (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [pairing_axes]
    simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero,
      ← coeff_zero_eq_eval_zero, coeff_evenAxis, mul_zero, pow_zero, one_mul]
    exact mul_pos (zero S fixed) (K.coeff_pos ha 0)
  have hu := sq_pos_of_ne_zero hw
  have he := even_inside S fixed ha hu
  have hj := odd_inside S fixed ha hu
  have hl := S.hl
  have h₄ := K.positive 4
  have h₅ := upper_pos K 5
  have h := (source S fixed).band.inside (div_pos hu hl) he.1 he.2 hj.1 hj.2
  rw [pairing_axes, (axes S fixed (w^2)).1, (axes S fixed (w^2)).2]
  field_simp at h ⊢
  linarith only [h]

end
end SPR.N5.FixedFourth
