import SPR.N5.FixedFirst.Embed
import SPR.General.Success.LeadingTerm

/-!
# The uniform physical quartic for a fixed linear coefficient

Undo the shear in the even component and rescale both components.
The strict leading surplus is exactly the positivity of T.
-/

namespace SPR.N5.FixedFirst

open Polynomial General General.WideBoxes General.RadiusBound Proper

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (fixed : K.lower 1 = K.upper 1)

/-- Ascending physical coefficients of the unpadded synthesis. -/
def coeffs : Fin 5 → ℝ :=
  let A := source S fixed
  ![K.upper 5 * S.l * A.x * (A.R + A.δ), K.upper 4 * (1 + A.J) * A.h,
    K.upper 5 * (A.R + A.δ + (A.R + 1) * A.x + A.v * (1 - A.τ) + A.A * A.J * A.h),
    K.upper 4 * (1 + A.J) / S.l, K.upper 5 * (A.R + 1 + A.A * A.J) / S.l]

def quartic : ℝ[X] := polynomial (n := 4) (coeffs S fixed)

theorem zero : 0 < (quartic S fixed).coeff 0 := by
  let A := source S fixed
  change 0 < (polynomial (n := 4) (coeffs S fixed)).coeff ((0 : Fin 5) : ℕ)
  rw [polynomial_coeff]
  exact mul_pos (mul_pos (mul_pos (upper_pos K 5) S.hl) A.xp)
    (add_pos_of_pos_of_nonneg A.R_pos A.dh)

theorem top : 0 < (quartic S fixed).coeff 4 := by
  let A := source S fixed
  change 0 < (polynomial (n := 4) (coeffs S fixed)).coeff ((4 : Fin 5) : ℕ)
  rw [polynomial_coeff]
  exact div_pos (mul_pos (upper_pos K 5)
    (add_pos_of_pos_of_nonneg (add_pos A.R_pos zero_lt_one) (mul_nonneg A.Ap.le A.gain))) S.hl

theorem degree : (quartic S fixed).natDegree = 4 :=
  (polynomial_degree_le _).antisymm (le_natDegree_of_ne_zero (top S fixed).ne')

theorem axes (u : ℝ) :
    let A := source S fixed
    (evenAxis (quartic S fixed)).eval u = K.upper 5 * S.l * A.W (u / S.l) ∧
    (oddAxis (quartic S fixed)).eval u = K.upper 4 * (1 + A.J) * (A.h - u / S.l) := by
  let A := source S fixed
  have hd := degree S fixed
  let b := quartic S fixed
  have he : (evenAxis b).natDegree < 3 := Nat.lt_succ_of_le (evenAxis_degree_le hd.le)
  have ho : (oddAxis b).natDegree < 2 := Nat.lt_succ_of_le (oddAxis_degree_le hd.le)
  have hc (i : Fin 5) : b.coeff i = coeffs S fixed i :=
    polynomial_coeff (n := 4) (coeffs S fixed) i
  have hl := S.hl
  dsimp only
  rw [eval_eq_sum_range' he, eval_eq_sum_range' ho]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis]
  have hc₀ : b.coeff 0 = coeffs S fixed 0 := hc 0
  have hc₁ : b.coeff 1 = coeffs S fixed 1 := hc 1
  have hc₂ : b.coeff 2 = coeffs S fixed 2 := hc 2
  have hc₃ : b.coeff 3 = coeffs S fixed 3 := hc 3
  have hc₄ : b.coeff 4 = coeffs S fixed 4 := hc 4
  rw [hc₀, hc₁, hc₂, hc₃, hc₄]
  simp [coeffs, Frame.W, Frame.P]
  constructor <;> field_simp <;> ring

private theorem convert_gain :
    K.lower 4 * (source S fixed).A = K.upper 4 :=
  mul_div_cancel₀ _ (K.positive 4).ne'

theorem leading {a : ℝ[X]} (ha : K.Contains a) :
    a.coeff 5 * (quartic S fixed).coeff 3 < a.coeff 4 * (quartic S fixed).coeff 4 := by
  let A := source S fixed
  have h₃ : (quartic S fixed).coeff 3 = K.upper 4 * (1 + A.J) / S.l :=
    polynomial_coeff (n := 4) (coeffs S fixed) 3
  have h₄ : (quartic S fixed).coeff 4 = K.upper 5 * (A.R + 1 + A.A * A.J) / S.l :=
    polynomial_coeff (n := 4) (coeffs S fixed) 4
  have hu : a.coeff 5 ≤ K.upper 5 := (ha.2 5).2
  have hl : K.lower 4 ≤ a.coeff 4 := (ha.2 4).1
  have hp := div_pos (mul_pos (upper_pos K 4)
    (add_pos_of_pos_of_nonneg zero_lt_one A.gain)) S.hl
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (h₃.symm ▸ hp.le))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hl (top S fixed).le)
  rw [h₃, h₄, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right S.hl]
  have h := A.T_pos
  unfold Frame.T Frame.e at h
  rw [← convert_gain S fixed]
  change K.upper 5 * (K.lower 4 * A.A * (1 + A.J)) < _
  linarith only [mul_pos (mul_pos (K.positive 4) (upper_pos K 5)) h]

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
  have he := even_inside S ha hu
  have hj := odd_inside S ha hu
  have hl := S.hl
  have h₄ := K.positive 4
  have h₅ := upper_pos K 5
  have h := (source S fixed).inside (q_fixed S fixed) (div_pos hu hl) he.1 he.2 hj.1 hj.2
  rw [pairing_axes, (axes S fixed (w^2)).1, (axes S fixed (w^2)).2,
    ← convert_gain S fixed]
  field_simp at h ⊢
  linarith only [h]

end
end SPR.N5.FixedFirst
