import SPR.N8.Gram.Test

/-!
# Closure of the quadratic bound under addition and scaling
-/

namespace SPR.N8.Gram

noncomputable section

namespace Safe

variable {f j k a b c r : ℝ}

theorem zero : Safe 0 0 0 := by simp [Safe]

theorem add (h : Safe f j k) (e : Safe a b c) : Safe (f + a) (j + b) (k + c) := by
  obtain ⟨hj, hk, hf⟩ := h
  obtain ⟨hb, hc, ha⟩ := e
  refine ⟨by positivity, by positivity, (add_le_add hf ha).trans ?_⟩
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have he : 2 * Real.sqrt (j * k) * Real.sqrt (b * c) ≤ j * c + b * k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (j * c - b * k)]
  linarith only [he]

theorem scale (h : Safe f j k) (hr : 0 ≤ r) : Safe (r * f) (r * j) (r * k) := by
  refine ⟨mul_nonneg hr h.1, mul_nonneg hr h.2.1, (mul_le_mul_of_nonneg_left h.2.2 hr).trans ?_⟩
  rw [mul_mul_mul_comm r j r k, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
  exact le_of_eq (by ring)

theorem cancel (h : Safe (f * r) (j * r) (k * r)) (hr : 0 < r) : Safe f j k := by
  simpa only [mul_comm r⁻¹, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    using h.scale (inv_nonneg.mpr hr.le)

end Safe

end
end SPR.N8.Gram
