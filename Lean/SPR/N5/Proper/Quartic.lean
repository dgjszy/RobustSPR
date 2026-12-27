import SPR.N5.Proper.Rectangle
import SPR.N5.Proper.Inside
import SPR.General.Lift.Reversal

/-!
# A single strict quartic for a quintic box with fixed constant

The two amplitude factors below undo the normalization of the axes.
All coefficients are determined by the box and the three initial cuts.
-/

namespace SPR.N5.Proper.Cuts

open Polynomial General General.WideBoxes General.RadiusBound

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (fixed : K.lower 0 = K.upper 0)

/-- Ascending coefficients in the original units. -/
def coeffs : Fin 5 → ℝ :=
  let F := S.frame fixed
  ![K.upper 5 * S.l * F.R * F.x, K.upper 4 * F.h,
    K.upper 5 * (F.R * (1 + F.x) + F.D), K.upper 4 / S.l, K.upper 5 * (F.R + 1) / S.l]

/-- The degree-four real numerator for every frequency and every member. -/
def quartic : ℝ[X] := polynomial (n := 4) (S.coeffs fixed)

theorem zero : 0 < (S.quartic fixed).coeff 0 := by
  change 0 < (polynomial (n := 4) (S.coeffs fixed)).coeff ((0 : Fin 5) : ℕ)
  rw [polynomial_coeff]
  exact mul_pos (mul_pos (mul_pos (upper_pos K 5) S.hl)
    (S.frame fixed).rpos) (S.frame fixed).xx

theorem degree : (S.quartic fixed).natDegree = 4 := by
  apply polynomial_degree
  exact (div_pos (mul_pos (upper_pos K 5)
    (add_pos (S.frame fixed).rpos zero_lt_one)) S.hl).ne'

theorem axes (u : ℝ) :
    let F := S.frame fixed
    (evenAxis (S.quartic fixed)).eval u = K.upper 5 * S.l * F.P (u / S.l) ∧
    (oddAxis (S.quartic fixed)).eval u = K.upper 4 * (F.h - u / S.l) := by
  have hd := (S.degree fixed).le
  have he := evenAxis_degree_le hd
  have ho := oddAxis_degree_le hd
  have hl := S.hl
  have hc (i : Fin 5) : (S.quartic fixed).coeff i = S.coeffs fixed i :=
    polynomial_coeff _ _
  dsimp only
  rw [eval_eq_sum_range' (show (evenAxis (S.quartic fixed)).natDegree < 3 by omega),
    eval_eq_sum_range' (show (oddAxis (S.quartic fixed)).natDegree < 2 by omega)]
  have h₀ : (S.quartic fixed).coeff 0 =
      K.upper 5 * S.l * (S.frame fixed).R * (S.frame fixed).x := hc 0
  have h₁ : (S.quartic fixed).coeff 1 = K.upper 4 * (S.frame fixed).h := hc 1
  have h₂ : (S.quartic fixed).coeff 2 =
      K.upper 5 * ((S.frame fixed).R * (1 + (S.frame fixed).x) + (S.frame fixed).D) := hc 2
  have h₃ : (S.quartic fixed).coeff 3 = K.upper 4 / S.l := hc 3
  have h₄ : (S.quartic fixed).coeff 4 =
      K.upper 5 * ((S.frame fixed).R + 1) / S.l := hc 4
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis,
    h₀, h₁, h₂, h₃, h₄, Frame.P]
  constructor <;> field_simp <;> ring

/-- Strictly positive leading coefficient of the quartic pairing in t. -/
theorem leading {a : ℝ[X]} (ha : K.Contains a) :
    a.coeff 5 * (S.quartic fixed).coeff 3 < a.coeff 4 * (S.quartic fixed).coeff 4 := by
  let F := S.frame fixed
  have h₁ : (S.quartic fixed).coeff 3 = K.upper 4 / S.l := polynomial_coeff
    (n := 4) (S.coeffs fixed) 3
  have h₂ : (S.quartic fixed).coeff 4 = K.upper 5 * (F.R + 1) / S.l := polynomial_coeff
    (n := 4) (S.coeffs fixed) 4
  have h₃ : K.upper 4 < K.lower 4 * (F.R + 1) := by
    have h' : K.upper 4 / K.lower 4 < F.R + 1 := by
      change F.A < _
      linarith only [F.excess]
    linarith only [(div_lt_iff₀ (K.positive 4)).mp h']
  have h₄ : K.lower 4 ≤ a.coeff 4 := (ha.2 4).1
  have h₅ : a.coeff 5 ≤ K.upper 5 := (ha.2 5).2
  rw [h₁, h₂, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right S.hl]
  linarith only [mul_le_mul_of_nonneg_right h₅ (upper_pos K 4).le,
    mul_lt_mul_of_pos_left h₃ (upper_pos K 5),
    mul_le_mul_of_nonneg_right h₄
      (mul_pos (upper_pos K 5) (add_pos F.rpos zero_lt_one)).le]

/-- The rectangle proof covers nonzero frequencies. The constant term handles zero. -/
theorem works (hs : K.Stable) {a : ℝ[X]} (ha : K.Contains a) (w : ℝ) :
    0 < ratioRe a (S.quartic fixed) w := by
  revert w
  apply (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [pairing_axes]
    simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero,
      ← coeff_zero_eq_eval_zero, coeff_evenAxis, mul_zero, pow_zero, one_mul]
    exact mul_pos (S.zero fixed) (K.coeff_pos ha 0)
  have hu := sq_pos_of_ne_zero hw
  have he := S.even_inside fixed ha hu
  have hj := S.odd_inside fixed ha hu
  have hl := S.hl
  have h₄ := K.positive 4
  have h₅ := K.positive 5
  have h := (S.frame fixed).rectangle (div_pos hu hl) he.1 he.2 hj.1 hj.2
  rw [pairing_axes, (S.axes fixed (w^2)).1, (S.axes fixed (w^2)).2]
  change 0 < K.upper 5 / K.lower 5 * (S.frame fixed).P _*_+
    K.upper 4 / K.lower 4*_*((S.frame fixed).h-_)*_ at h
  field_simp at h ⊢
  linarith only [h]

end
end SPR.N5.Proper.Cuts
