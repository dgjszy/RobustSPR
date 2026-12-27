import SPR.N5.Saturation.Expansion
import SPR.N5.Saturation.Inside

/-!
# Attaining the limiting ratio of the top two coefficients

A strict quintic source box may have all six intervals of positive
width. The auxiliary numerator here has degree six.
-/

namespace SPR.N5.Saturation

open Polynomial General General.WideBoxes General.RadiusBound Proper FixedFirst

variable {K : RawBox 5} (S : Cuts K) {k : ℝ}

theorem strict (hs : K.Stable) (hk : (rawSource S).Window k)
    {a : ℝ[X]} (ha : K.Contains a) : ∀ w : ℝ, 0 < ratioRe a (sextic S k) w := by
  apply (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [pairing_axes]
    simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero,
      ← coeff_zero_eq_eval_zero, coeff_evenAxis, mul_zero, pow_zero, one_mul]
    have h₀ : (sextic S k).coeff 0 =
        K.upper 5 * S.l * (rawSource S).physical k 0 := coeffs S k 0
    rw [h₀]
    exact mul_pos (mul_pos (mul_pos (upper_pos K 5) S.hl)
      ((rawSource S).cubic_zero hk)) (K.coeff_pos ha 0)
  have hu := sq_pos_of_ne_zero hw
  have he := even_inside S ha hu
  have hj := odd_inside S ha hu
  have hl := S.hl
  have h₄ := K.positive 4
  have h₅ := upper_pos K 5
  have h := (rawSource S).strict_inside hk (div_pos hu hl) he.1 he.2 hj.1 hj.2
  have hc : K.lower 4 * (rawSource S).A = K.upper 4 := mul_div_cancel₀ _ h₄.ne'
  rw [pairing_axes, (axes S k (w^2)).1, (axes S k (w^2)).2, ← hc]
  field_simp at h ⊢
  linarith only [h]

/-- A strict numerator attaining the limiting ratio at the worst source. -/
theorem endpoint (hs : K.Stable) :
    ∃ g : ℝ[X], g.natDegree = 6 ∧ 0 < g.coeff 5 ∧
      g.coeff 6 * K.upper 4 = g.coeff 5 * K.lower 5 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a g w := by
  obtain ⟨S⟩ := Proper.cuts hs
  obtain ⟨k, hk⟩ := (rawSource S).window
  exact ⟨_, degree S k, fifth S k, saturated S k, fun _ ha ↦ strict S hs hk ha⟩

end SPR.N5.Saturation
