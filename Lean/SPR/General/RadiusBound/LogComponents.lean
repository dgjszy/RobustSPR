import SPR.General.RadiusBound.PickDisk
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The two logarithmic Pick components

For a real-normalized Pick function the logarithm of its shift by an
upper-half-plane constant is well-defined. An integral along the
straight segment proves the sign after division by the inverse shift.
-/
namespace SPR.General.RadiusBound

open Complex Set MeasureTheory

noncomputable section

/-- The logarithmic increment with its normalization at zero. -/
def shiftedLog (D : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.log (D+g z)-Complex.log D

private theorem slit_of_im_pos {z : ℂ} (h : 0 < z.im) : z ∈ slitPlane := by
  exact mem_slitPlane_iff.mpr (Or.inr h.ne')

private theorem shifted_nonzero {D z : ℂ} (hD : 0 < D.im) (hz : 0 ≤ z.im) :
    D+z ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  simp at hh
  linarith only [hh,hD,hz]

private theorem log_increment_integral {D z : ℂ} (hD : 0 < D.im) (hz : 0 ≤ z.im) :
    Complex.log (D+z)-Complex.log D =
      ∫ v : ℝ in 0..1, z/(D+(v : ℂ)*z) := by
  have hint (v : ℝ) (hv : v ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun v : ℝ ↦ Complex.log (D+(v : ℂ)*z))
        (z/(D+(v : ℂ)*z)) v := by
    have hv0 : 0 ≤ v := (by simpa [uIcc_of_le zero_le_one] using hv : v ∈ Icc 0 1).1
    have hδ : 0 < (D+(v : ℂ)*z).im := by
      simpa only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using
        add_pos_of_pos_of_nonneg hD (mul_nonneg hv0 hz)
    have hlin : HasDerivAt (fun x : ℝ ↦ D+(x : ℂ)*z) z v := by
      have hh := ((hasDerivAt_id v).ofReal_comp.const_mul z).const_add D
      simpa only [id_eq, Complex.ofReal_one, mul_one, one_mul, mul_comm z] using hh
    have h := (Complex.hasDerivAt_log (slit_of_im_pos hδ)).scomp v hlin
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using! h
  have hc : ContinuousOn (fun v : ℝ ↦ z/(D+(v : ℂ)*z)) (uIcc (0 : ℝ) 1) := by
    apply continuous_const.continuousOn.div₀
    · fun_prop
    · intro v hv
      apply shifted_nonzero hD
      have hv0 : 0 ≤ v := (by simpa [uIcc_of_le zero_le_one] using hv : v ∈ Icc 0 1).1
      simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using mul_nonneg hv0 hz
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hint hc.intervalIntegrable
  simpa using he.symm

/-- Multiplying the logarithmic increment by the shift gives a Pick function
whose mass is the derivative of the original function at zero. -/
theorem shiftedLog_normalized {D : ℂ} {g : ℂ → ℂ} {m : ℝ} (hD : 0 < D.im)
    (hg : NormalizedPick g m) :
    NormalizedPick (fun z ↦ D*shiftedLog D g z) m := by
  have hslitD := slit_of_im_pos hD
  have hne : D ≠ 0 := fun h ↦ hD.ne' (by simp [h])
  have ha (z : ℂ) (hgz : AnalyticAt ℂ g z) (hpos : 0 < (D+g z).im) :
      AnalyticAt ℂ (fun z ↦ D*shiftedLog D g z) z := by
    unfold shiftedLog
    have hlin : AnalyticAt ℂ (fun u ↦ D+g u) z := analyticAt_const.add hgz
    have hl := hlin.clog (slit_of_im_pos hpos)
    exact analyticAt_const.mul (hl.sub analyticAt_const)
  refine ⟨?_, ?_, ha 0 hg.analyticZero (by simp [hg.zero,hD]),
    by simp [shiftedLog,hg.zero], ?_⟩
  · intro z hz
    exact ha z (hg.analyticUpper z hz) (by
      simpa only [Complex.add_im] using add_pos_of_pos_of_nonneg hD (hg.im_nonneg z hz))
  · intro z hz
    let y := g z
    have hy : 0 ≤ y.im := hg.im_nonneg z hz
    have he := log_increment_integral hD hy
    change 0 ≤ (D*(Complex.log (D+y)-Complex.log D)).im
    rw [he, ← intervalIntegral.integral_const_mul]
    have hint : IntervalIntegrable (fun v : ℝ ↦ D*(y/(D+(v : ℂ)*y))) volume 0 1 := by
      have hcon : ContinuousOn (fun v : ℝ ↦ D*(y/(D+(v : ℂ)*y))) (uIcc (0 : ℝ) 1) := by
        apply continuous_const.continuousOn.mul
        apply continuous_const.continuousOn.div₀
        · fun_prop
        · intro v hv
          have hv0 : 0 ≤ v :=
            (by simpa [uIcc_of_le zero_le_one] using hv : v ∈ Icc 0 1).1
          apply shifted_nonzero hD
          simpa [Complex.mul_im] using mul_nonneg hv0 hy
      exact hcon.intervalIntegrable
    have him := Complex.imCLM.intervalIntegral_comp_comm hint
    change (∫ v in (0:ℝ)..1, (D*(y/(D+(v : ℂ)*y))).im) =
      (∫ v in (0:ℝ)..1, D*(y/(D+(v : ℂ)*y))).im at him
    rw [← him]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    by_cases hzero : y = 0
    · simp [hzero]
    have hdne : D+(v : ℂ)*y ≠ 0 := shifted_nonzero hD (by
      simpa [Complex.mul_im] using mul_nonneg hv.1 hy)
    have hx : D*(y/(D+(v : ℂ)*y)) = (y⁻¹+(v : ℂ)*D⁻¹)⁻¹ := by
      field_simp [hne, hzero, hdne]
      <;> ring
    rw [hx, Complex.inv_im]
    apply div_nonneg _ (normSq_nonneg _)
    have hDinv : (D⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hD) (normSq_pos.mpr hne)
    have hyinv : (y⁻¹).im ≤ 0 := by
      rw [Complex.inv_im]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (normSq_nonneg _)
    simp only [add_im, mul_im, ofReal_re,ofReal_im,zero_mul,add_zero]
    exact neg_nonneg.mpr (add_nonpos hyinv (mul_nonpos_of_nonneg_of_nonpos hv.1 hDinv.le))
  · have hlin : HasDerivAt (fun z ↦ D+g z) (m : ℂ) 0 := hg.derivative.const_add D
    have hl := ((Complex.hasDerivAt_log (by simpa [hg.zero] using hslitD)).comp 0 hlin)
      |>.sub_const (Complex.log D) |>.const_mul D
    convert! hl using 1
    simp [hg.zero, ← mul_assoc, mul_inv_cancel₀ hne]

end
end SPR.General.RadiusBound
