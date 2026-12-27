import SPR.N8.Chord44.ChordMap

/-!
# A double zero of the normalized quartic

If the last contact stays in cell four, the residual vanishes at Y.
After removing this square the quadratic is still nonnegative up to
the endpoint. In particular the estimate also holds at a fourth-order
contact, where cancellation at the contact itself is unavailable.
-/

namespace SPR.N8.Chord44

open Set Filter

noncomputable section

private theorem continuous_remove {Y : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ t ≤ 1, 0 ≤ (t - Y) ^ 2 * f t) {z : ℝ} (hz : z < 1) : 0 ≤ f z := by
  by_cases he : z = Y
  · subst z
    have hs : closure (Iio Y) ⊆ {t | 0 ≤ f t} := by
      apply closure_minimal _ (isClosed_le continuous_const hc)
      intro t ht
      exact nonneg_of_mul_nonneg_right (h _ (lt_trans ht hz).le)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt ht)))
    rw [closure_Iio] at hs
    exact hs (show Y ≤ Y from le_rfl)
  exact nonneg_of_mul_nonneg_right (h _ hz.le) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))

private theorem quartic {g c d e Y l : ℝ} (hy : 0 < Y) (hy' : Y < 1)
    (hl : 0 < l) (hl' : l < 1) (he : e = Y ^ 2 * l ^ 2)
    (h : ∀ t ≤ 1, 0 ≤ t ^ 4 - g * t ^ 3 + c * t ^ 2 - d * t + e)
    (hz : Y ^ 4 - g * Y ^ 3 + c * Y ^ 2 - d * Y + e = 0) :
    g - 2 * Y ≤ 2 * l ∧ d / e = 2 / Y + (g - 2 * Y) / l ^ 2 := by
  have hm : IsLocalMin (fun t ↦ t^4-g*t^3+c*t^2-d*t+e) Y := by
    filter_upwards [Iio_mem_nhds hy'] with t ht
    rw [hz]
    exact h t ht.le
  have hx := hasDerivAt_id' Y
  have hd := hm.hasDerivAt_eq_zero (((((hx.pow 4).sub ((hx.pow 3).const_mul g)).add
    ((hx.pow 2).const_mul c)).sub (hx.const_mul d)).add_const e)
  norm_num at hd
  have hc : c = l^2+2*Y*(g-2*Y)+Y^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos hy).ne'
    linear_combination Y*hd - hz + he
  have hd' : d = 2*Y*l^2+Y^2*(g-2*Y) := by linarith only [hd,congrArg ((2*Y)*·) hc]
  have hh (t : ℝ) (ht : t ≤ 1) : 0 ≤ (t-Y)^2*(t^2-(g-2*Y)*t+l^2) := by
    apply (h t ht).trans_eq
    rw [hc,hd',he]
    ring
  have hs := continuous_remove (f := fun t ↦ t^2-(g-2*Y)*t+l^2) (by fun_prop) hh hl'
  constructor
  · apply le_of_mul_le_mul_right _ hl
    linarith only [hs]
  · rw [hd',he]
    field_simp

namespace Expanded.Sheets

variable {P : Expanded} (D : P.Sheets)

/-- The forward mixed term and the reverse mixed term are coupled. -/
theorem double (h : P.switched = false) {l : ℝ} (hl : 0 < l) (hl' : l < 1)
    (he : D.Q.e = P.Y ^ 2 * l ^ 2) :
    D.Q.b - 2 * P.Y ≤ 2 * l ∧ D.Q.d / D.Q.e = 2 / P.Y + (D.Q.b - 2 * P.Y) / l ^ 2 := by
  apply quartic (c := D.Q.c) P.Yp P.Y1 hl hl' he
  · intro t ht
    rw [← D.poly_eq]
    exact D.pos ht
  · rw [← D.poly_eq]
    exact D.same h

end Expanded.Sheets
end
end SPR.N8.Chord44
