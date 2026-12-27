import SPR.General.RadiusBound.CircleTests
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite oriented interval functionals

The trace of the logarithm is a finite signed sum of interval integrals.
Linearity and the compact Fubini identity here let the disk test act
directly on that trace.
-/
namespace SPR.General.RadiusBound

open MeasureTheory Complex Set Metric Real

noncomputable section

/-- A finite linear combination of intervals oriented from zero. -/
def traceIntegral {N : ℕ} (s v : Fin N → ℝ) (g : ℝ → ℂ) : ℂ :=
  ∑ j, (s j : ℂ)*(∫ t in 0..v j, g t)

/-- Multiplying a trace test by a constant commutes with its integral. -/
theorem traceIntegral_mul {N : ℕ} (s v : Fin N → ℝ) (k : ℂ) (g : ℝ → ℂ) :
    traceIntegral s v (fun t ↦ k*g t) = k*traceIntegral s v g := by
  simp only [traceIntegral, intervalIntegral.integral_const_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The oriented trace is additive for differences of continuous tests. -/
theorem traceIntegral_sub {N : ℕ} (s v : Fin N → ℝ) {g f : ℝ → ℂ}
    (hg : Continuous g) (hf : Continuous f) :
    traceIntegral s v (fun t ↦ g t-f t) = traceIntegral s v g-traceIntegral s v f := by
  unfold traceIntegral
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    mul_sub]

set_option maxHeartbeats 1000000 in
/-- One can move the normalized mean through an oriented interval
when the function is jointly continuous on the circle and the real line. -/
theorem unitMean_interval_swap {g : ℂ → ℝ → ℂ}
    (hg : ContinuousOn (Function.uncurry g)
      (sphere (0 : ℂ) |(1 : ℝ)| ×ˢ (univ : Set ℝ))) (a b : ℝ) :
    unitMean (fun w ↦ ∫ v in a..b, g w v) =
      ∫ v in a..b, unitMean (fun w ↦ g w v) := by
  let f (v θ : ℝ) := g (circleMap 0 1 θ) v
  have hf : Continuous (Function.uncurry f) := by
    let p (x : ℝ×ℝ) : ℂ×ℝ := (circleMap 0 1 x.2, x.1)
    have hp : Continuous p := by unfold p; fun_prop
    apply hg.comp_continuous hp
    intro x
    exact ⟨circleMap_mem_sphere' 0 1 x.2, mem_univ _⟩
  have hcompact : IsCompact (uIcc a b ×ˢ Icc (0 : ℝ) (2*Real.pi)) :=
    isCompact_uIcc.prod isCompact_Icc
  have hint := hf.continuousOn.integrableOn_compact (μ := volume.prod volume) hcompact
  have hres : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (Ioc 0 (2*Real.pi)))) := by
    rw [Measure.prod_restrict, ← IntegrableOn]
    exact hint.mono_set (Set.prod_mono uIoc_subset_uIcc Ioc_subset_Icc_self)
  have hs := MeasureTheory.intervalIntegral_integral_swap hres
  unfold unitMean Real.circleAverage
  rw [intervalIntegral.integral_smul]
  apply congrArg (fun z : ℂ ↦ (2 * Real.pi)⁻¹ • z)
  simpa [f, intervalIntegral.integral_of_le Real.two_pi_pos.le] using! hs.symm

/-- Joint continuity also gives integrability of the interval integral
as a function on the circle. -/
theorem interval_on_circle_integrable {g : ℂ → ℝ → ℂ}
    (hg : ContinuousOn (Function.uncurry g)
      (sphere (0 : ℂ) |(1 : ℝ)| ×ˢ (univ : Set ℝ))) (a b : ℝ) :
    CircleIntegrable (fun w ↦ ∫ v in a..b, g w v) 0 1 := by
  unfold CircleIntegrable
  apply Continuous.intervalIntegrable
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let p (x : ℝ×ℝ) : ℂ×ℝ := (circleMap 0 1 x.1, x.2)
  have hp : Continuous p := by unfold p; fun_prop
  exact hg.comp_continuous hp (fun x ↦ ⟨circleMap_mem_sphere' 0 1 x.1, mem_univ _⟩)

/-- The normalized mean commutes with the original finite trace. -/
theorem unitMean_trace_swap {g : ℂ → ℝ → ℂ}
    (hg : ContinuousOn (Function.uncurry g)
      (sphere (0 : ℂ) |(1 : ℝ)| ×ˢ (univ : Set ℝ)))
    {N : ℕ} (s v : Fin N → ℝ) :
    unitMean (fun w ↦ traceIntegral s v (g w)) =
      traceIntegral s v (fun t ↦ unitMean (fun w ↦ g w t)) := by
  unfold traceIntegral unitMean
  rw [Real.circleAverage_fun_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [unitMean_mul_const]
    exact congrArg ((s j : ℂ) * ·) (unitMean_interval_swap hg 0 (v j))
  · intro j _
    exact (interval_on_circle_integrable hg 0 (v j)).const_mul (s j : ℂ)

/-- An off-one boundary comparison is enough for an inequality of means. -/
theorem unitMean_le_off_one {f g : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1)
    (h : ∀ w ∈ sphere (0 : ℂ) |(1 : ℝ)|, w ≠ 1 → f w ≤ g w) :
    unitMean f ≤ unitMean g := by
  unfold unitMean
  rw [← sub_nonneg, ← Real.circleAverage_fun_sub hg hf]
  let k (w : ℂ) := max (g w-f w) 0
  have hEq : (fun w ↦ g w-f w) =ᶠ[Filter.codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|)] k := by
    filter_upwards [Filter.self_mem_codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|),
      compl_singleton_mem_codiscreteWithin (1 : ℂ)] with w hw hne
    exact (max_eq_left (sub_nonneg.mpr (h w hw hne))).symm
  rw [Real.circleAverage_congr_codiscreteWithin hEq one_ne_zero]
  exact Real.circleAverage_nonneg_of_nonneg (fun w _ ↦ le_max_right _ _)

end
end SPR.General.RadiusBound
