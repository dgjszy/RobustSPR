import SPR.N9.TerminalGap.Quadratic

/-!
# Removing the whole quadratic without estimating its coefficients

A double contact with (h - t)f determines two of the three coefficients.
At h the entire contribution from f vanishes. Testing a lower supporting
line for f at v then compares the two spectral heights directly.
-/
namespace SPR.N9.SixthLine
noncomputable section
open Polynomial Set Topology Filter FreePin.Layout

variable {v x h d : ℝ} {L : ℝ[X]} {f : ℝ → ℝ}

/-- Equal value and first derivative follow from an interior contact. -/
theorem contact (hf : HasDerivAt f d x) (hz : L.eval x = (h - x) * f x)
    (hm : ∀ᶠ t in 𝓝 x, (h - t) * f t ≤ L.eval t) :
    L.derivative.eval x = (h - x) * d - f x := by
  have hp := (L.hasDerivAt x).sub (((hasDerivAt_id' x).const_sub h).mul hf)
  have hu : IsLocalMin (fun t => L.eval t - (h - t) * f t) x := by
    filter_upwards [hm] with t ht
    change L.eval x - (h - x) * f x ≤ L.eval t - (h - t) * f t
    rw [hz, sub_self]
    exact sub_nonneg.mpr ht
  have he := hu.hasDerivAt_eq_zero hp
  linarith only [he]

theorem tangent_value (hl : L.natDegree ≤ 2) (hz : L.eval x = (h - x) * f x)
    (he : L.derivative.eval x = (h - x) * d - f x) (t : ℝ) :
    L.eval t - (h - t) * (f x + (t - x) * d) = (t - x) ^ 2 * (L.coeff 2 + d) := by
  rw [exact_quadratic hl x t, hz, he]
  ring

/-- The coefficient of the quadratic is gone, even for a higher contact. -/
theorem compare (hl : L.natDegree ≤ 2) (hv : v < h)
    (hz : L.eval x = (h - x) * f x)
    (hm : ∀ᶠ t in 𝓝 x, (h - t) * f t ≤ L.eval t)
    (hf : HasDerivAt f d x) (hg : f x + (v - x) * d ≤ f v) :
    (L.eval v - (h - v) * f v) * (h - x) ^ 2 ≤ L.eval h * (x - v) ^ 2 := by
  have ht := tangent_value hl hz (contact hf hz hm)
  have hh := ht h
  rw [sub_self, zero_mul, sub_zero] at hh
  refine le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hv.le)) _) (sq_nonneg _)) ?_
  rw [ht v, hh]
  exact le_of_eq (by ring)

end
end SPR.N9.SixthLine
