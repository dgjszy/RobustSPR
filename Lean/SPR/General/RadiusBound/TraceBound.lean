import SPR.General.RadiusBound.TraceLog
import SPR.General.RadiusBound.RationalCalculus
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Fixed test bound for the signed reciprocal trace

The two oriented tests use the same strict triangle margin. Negative
multiplicities occur only at the endpoints where the primitives vanish.
-/
namespace SPR.General.RadiusBound.RationalTest

open Complex
noncomputable section

private def reflectedPrimitive (x : ℝ) : ℂ := star (primitive (-x))

private def reflectedSlope (x : ℝ) : ℂ := -star (slope (-x))

private def reflectedDiskSlope (z : ℂ) : ℂ := -star (diskSlope (star z))

private theorem differentiable_reflected : Differentiable ℂ reflectedDiskSlope := by
  intro z
  have h := (differentiable_diskSlope (star z)).star_star.neg
  change DifferentiableAt ℂ (fun z ↦ -star (diskSlope (star z))) z
  simpa [Function.comp_def] using h

private theorem reflectedDiskSlope_at (x : ℝ) :
    reflectedDiskSlope (cayleyAt 1 x) = reflectedSlope x := by
  have hz : star (cayleyAt 1 (x : ℂ)) = cayleyAt (-1) (((-x : ℝ) : ℂ)) := by
    change (starRingEnd ℂ) (cayleyAt 1 (x : ℂ)) = _
    simp only [cayleyAt, map_div₀, map_add, map_sub, Complex.conj_ofReal,
      Complex.conj_I, map_one, Complex.ofReal_neg, Complex.ofReal_one]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [reflectedDiskSlope, reflectedSlope, hz, cayleyAt_eq, diskSlope_at_cayley]

private theorem hasDerivAt_reflected (x : ℝ) :
    HasDerivAt reflectedPrimitive (reflectedSlope x) x := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -x) (-1) x := by
    simpa using! (hasDerivAt_id x).neg
  have h := ((hasDerivAt_primitive (-x)).scomp x hlin).star
  simpa [reflectedPrimitive, reflectedSlope, smul_eq_mul] using! h

private theorem interval_trace_of_primitive {N : ℕ} (s v : Fin N → ℝ)
    {G F : ℝ → ℂ} (hG : Continuous G) (hF : ∀ x, HasDerivAt F (G x) x)
    (hs : ∑ j, s j = 0) :
    (traceIntegral s v G).re = ∑ j, s j*(F (v j)).re := by
  unfold traceIntegral
  have he (j : Fin N) : (∫ x in 0..v j, G x) = F (v j)-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hG.intervalIntegrable 0 (v j))
  simp only [he, Complex.re_sum, Complex.mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
    zero_mul]
  simp [← Complex.ofReal_sum, hs]

private theorem slope_continuous : Continuous slope := by
  have hc : Continuous cayley := continuous_iff_continuousAt.mpr
    (fun x ↦ (hasDerivAt_cayley x).continuousAt)
  exact (show slope = diskSlope ∘ cayley from (funext diskSlope_at_cayley).symm) ▸
    differentiable_diskSlope.continuous.comp hc

private theorem endpoint_values {r : ℝ} (hr : |r| = 1) :
    (primitive r).re = 0 ∧ (reflectedPrimitive r).re = 0 ∧ 1/r-r=0 := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hr with rfl | rfl
  · simp [primitive_endpoints.1, primitive_endpoints.2, reflectedPrimitive]
  · simp [primitive_endpoints.1, primitive_endpoints.2, reflectedPrimitive]

/-- A single constant strictly below 131 / 50 bounds both signs of the
reciprocal trace by the full absolute kernel mass. -/
theorem reciprocalTrace_bound :
    ∃ C : ℝ, 0 < C ∧ C < 131/50 ∧
      ∀ {N P : ℕ} (s v : Fin N → ℝ) (u d : Fin P → ℝ),
        (∑ j, s j = 0) → (∀ j, 1 ≤ |v j|) →
        (∀ j, 0 ≤ s j ∨ |v j|=1) →
        (∑ j, s j*v j = ∑ j, d j) →
        (∀ z : ℂ, 0 < z.im → exp (traceLog s v z) = 1+∑ j, (d j : ℂ)*traceKernel z (u j)) →
        |∑ j, s j*(1/v j-v j)| ≤ C*∑ j, |d j| := by
  obtain ⟨δ,hδ,hδ₁,hmargin⟩ := uniform_triangle_margin
  let C : ℝ := 131/50-δ
  refine ⟨C, by dsimp [C]; linarith only [hδ₁], by dsimp [C]; linarith only [hδ], ?_⟩
  intro N P s v u d hs hv hsign hm hex
  have hplus := traceLog_triangle_bound s v u d hm hex differentiable_diskSlope (-1)
    (k := 5/4) (β := 1847/1000) (C := C) (by norm_num)
    (fun r ↦ by
      rw [cayleyAt_eq, diskSlope_at_cayley]
      linarith only [imaginary_floor r])
    (fun r ↦ by
      rw [cayleyAt_eq, diskSlope_at_cayley]
      have h := (hmargin r).1
      simp [positiveLogWeight, Complex.mul_re, Complex.mul_im]
      change _ ≤ (131/50-δ)-(5/4)*(1847/1000)
      linarith only [h])
    (fun r ↦ by
      rw [cayleyAt_eq, diskSlope_at_cayley]
      have h := (hmargin r).2
      simp [negativeLogWeight, Complex.mul_re, Complex.mul_im]
      dsimp only [C]
      linarith only [h])
  have hminus := traceLog_triangle_bound s v u d hm hex differentiable_reflected 1
    (k := 4/5) (β := 1847/1000) (C := C) (by norm_num)
    (fun r ↦ by
      rw [reflectedDiskSlope_at]
      have h := imaginary_floor (-r)
      simp [reflectedSlope]
      linarith only [h])
    (fun r ↦ by
      rw [reflectedDiskSlope_at]
      have h := (hmargin (-r)).2
      simp [positiveLogWeight, reflectedSlope, Complex.mul_re, Complex.mul_im]
      dsimp only [C]
      linarith only [h])
    (fun r ↦ by
      rw [reflectedDiskSlope_at]
      have h := (hmargin (-r)).1
      simp [negativeLogWeight, reflectedSlope, Complex.mul_re, Complex.mul_im]
      change _ ≤ (131/50-δ)-(1847/1000)/(4/5)
      linarith only [h])
  simp only [cayleyAt_eq, diskSlope_at_cayley] at hplus
  simp only [reflectedDiskSlope_at] at hminus
  rw [interval_trace_of_primitive s v slope_continuous hasDerivAt_primitive hs] at hplus
  have hcont : Continuous reflectedSlope := (continuous_star.comp
    (slope_continuous.comp continuous_neg)).neg
  rw [interval_trace_of_primitive s v hcont hasDerivAt_reflected hs] at hminus
  apply abs_le.mpr
  constructor
  · have hl : ∑ j, -(s j*(1/v j-v j)) ≤ ∑ j, s j*(reflectedPrimitive (v j)).re := by
      apply Finset.sum_le_sum
      intro j _
      rcases hsign j with hp | he
      · have h := exterior_majorant (by simpa using hv j : 1 ≤ |-v j|)
        have e : (-v j)⁻¹-(-v j) = -(1/v j-v j) := by rw [inv_neg, one_div]; ring
        rw [e] at h
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (by simpa [reflectedPrimitive] using h) hp
      · rw [(endpoint_values he).2.1, (endpoint_values he).2.2, mul_zero, neg_zero]
    rw [Finset.sum_neg_distrib] at hl
    linarith only [hl,hminus]
  · apply le_trans _ hplus
    apply Finset.sum_le_sum
    intro j _
    rcases hsign j with hp | he
    · exact mul_le_mul_of_nonneg_left (by simpa [one_div] using exterior_majorant (hv j)) hp
    · rw [(endpoint_values he).1, (endpoint_values he).2.2, mul_zero]

end
end SPR.General.RadiusBound.RationalTest
